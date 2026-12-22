"""Compile the four-term proof with bounded concurrency and replay its theorems.

Requires the pinned Mathlib cache. Use Python 3.11 or newer.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import time


ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
LIB = Path(".lake/build/lib/lean")
OUT = ROOT / LIB
LOG = ROOT / ".lake/four-logs"
MANIFEST = ROOT / "lake-manifest.json"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta) +)*import +(?:all +)?([\w.']+)", re.M)
LEAN = ["lean", "-j2", "-s65536"]


def environment():
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    packages = json.loads(MANIFEST.read_text())["packages"]
    paths = [ROOT / ".lake/packages" / p["name"] / LIB for p in packages]
    if not any((p / "Mathlib/Data/Nat/Squarefree.olean").exists() for p in paths):
        raise SystemExit("Run lake exe cache get before building.")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [OUT, *paths]))
    version = subprocess.check_output(["lean", "--version"], env=env, cwd=ROOT, text=True)
    if "5045d0056413266e57c625dcd7c365b10e377c52" not in version:
        raise SystemExit(f"Unexpected Lean revision: {version}")
    print(version.strip(), flush=True)
    return env


def options(name):
    if name == "Architect" or name.startswith("Architect."):
        return []
    if name.startswith("PrimeNumberTheoremAnd."):
        return ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    return ["-DautoImplicit=false"]


def plan():
    """Read imports, derive build keys and prioritize long chains of dependencies."""
    files = {".".join(p.relative_to(SRC).with_suffix("").parts): p for p in SRC.rglob("*.lean")}
    content = {n: p.read_bytes() for n, p in files.items()}
    deps = {n: [m for m in IMPORT.findall(b.decode("utf8")) if m in files]
            for n, b in content.items()}
    order = list(TopologicalSorter(deps).static_order())
    keys = {}
    start = sha256(MANIFEST.read_bytes() + (ROOT / "lean-toolchain").read_bytes())
    for name in order:
        digest = start.copy()
        digest.update(json.dumps([name, *LEAN, *options(name)]).encode())
        for module in deps[name]:
            digest.update(keys[module].encode())
        digest.update(content[name])
        keys[name] = digest.hexdigest()
    priorities = {name: 0 for name in order}
    for name in reversed(order):
        for module in deps[name]:
            priorities[module] = min(priorities[module], priorities[name] - 1)
    return files, deps, keys, priorities


def compile_module(name, source, key, env, rebuild):
    rel = source.relative_to(SRC)
    obj = OUT / rel.with_suffix(".olean")
    info = obj.with_suffix(".ilean")
    stamp = LOG / f"{name}.sha256"
    if not rebuild and stamp.is_file() and stamp.read_text() == key:
        if obj.is_file() and info.is_file():
            return False
    stamp.unlink(missing_ok=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    cmd = [*LEAN, *options(name), "-o", obj, "-i", info, rel]
    log = LOG / f"{name}.log"
    with log.open("wb") as stream:
        job = subprocess.run(cmd, cwd=SRC, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if job.returncode:
        raise SystemExit(f"{name} failed ({job.returncode}). See {log}\n{log.read_text()[-4096:]}")
    if name == "FourBound" or "warning:" in log.read_text():
        print(log.read_text().strip(), flush=True)
    stamp.write_text(key)
    return True


def build(env, jobs, rebuild):
    files, deps, keys, priorities = plan()
    graph = TopologicalSorter(deps)
    graph.prepare()
    ready, pending = [], {}
    done = changed = 0
    now = time.monotonic()
    print(f"Checking {len(files)} source modules with at most {jobs} Lean processes", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                heapq.heappush(ready, (priorities[name], name))
            while ready and len(pending) < jobs:
                _, name = heapq.heappop(ready)
                task = pool.submit(compile_module, name, files[name], keys[name], env, rebuild)
                pending[task] = name
            for task in wait(pending, return_when=FIRST_COMPLETED).done:
                name = pending.pop(task)
                changed += int(task.result())
                graph.done(name)
                done += 1
                if done % 25 == 0 or done == len(files):
                    seconds = time.monotonic() - now
                    print(f"{done}/{len(files)} complete, {changed} built, {seconds:.0f}s", flush=True)


def verify(env):
    if not (OUT / "FourBound.olean").is_file():
        raise SystemExit("Build FourBound first.")
    subprocess.run([*LEAN, "-o", OUT / "Reference.olean", "Reference.lean"],
                   cwd=ROOT, env=env, check=True)
    subprocess.run([*LEAN, "--run", "VerifyFour.lean"], cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=2, help="concurrent Lean processes")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--rebuild", action="store_true", help="compile each source again")
    choice.add_argument("--verify-only", action="store_true", help="check existing proof objects")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    env = environment()
    LOG.mkdir(parents=True, exist_ok=True)
    if not args.verify_only:
        build(env, args.jobs, args.rebuild)
    verify(env)


if __name__ == "__main__":
    main()
