"""Check and stage only the Project 11 sources imported by this proof."""
from argparse import ArgumentParser
from tempfile import TemporaryDirectory

from pathlib import Path
from hashlib import sha256
import re
import runpy

PROOF_ROOT = "MeanScale"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta) +)*import +(?:all +)?([\w.']+)", re.M)

def collect(project, proof, package=PROOF_ROOT):
    roots = {"P": project, "Q": project, "Three": proof}
    src = {}
    packages = {"Cutoff", package}
    pending = [f"Three.{p}.{part}" for p in sorted(packages) for part in ("Tests", "Verify")]
    while pending:
        name = pending.pop()
        if name in src:
            continue
        root = name.partition(".")[0]
        if root in {"Std", "Init", "Batteries", "Mathlib", "Lean", "Aesop"}:
            continue
        if root not in roots:
            raise ValueError(f"Unexpected module {name}")
        f = roots[root].joinpath(*name.split(".")).with_suffix(".lean")
        b = f.read_bytes().replace(b"\r\n", b"\n")
        src[name] = b
        pending.extend(IMPORT.findall(b.decode()))
    return src

def digest(src):
    h = sha256()
    for name in sorted(src):
        if name.startswith(("P.", "Q.")):
            h.update(name.encode() + b"\n")
            h.update(sha256(src[name]).digest())
    return h.hexdigest()

SOURCE_HASH = "202a5b24761683220fa6e3b5a3b9c5933830f4bd66bb7c9dd7c619993928f00a"
STAGED_HASH = "567a871dce367a0ba8c94f70289eb973ea09e7196e0236c340bbf09b25ce1bf9"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project11", type=Path, nargs="?",
                        default=Path(__file__).resolve().parent / "vendor/project-11",
                        help="Original Arithmetic/project-11 directory")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    src = collect(args.project11 / "src", here)
    actual = digest(src)
    if actual != SOURCE_HASH:
        raise SystemExit(f"Different Project 11 closure: {actual}")
    adapt = runpy.run_path(str(here / 'profile_sources.py'))['adapt']
    src = {name: adapt(name.rsplit(".", 1)[-1], data) if name.startswith("P.") else data
           for name, data in src.items()}
    if digest(src) != STAGED_HASH:
        raise SystemExit("Unexpected specialized Project 11 sources")
    target = here / ".lake" / f"project-11-{STAGED_HASH[:16]}"
    target.parent.mkdir(exist_ok=True)
    if target.exists():
        if digest(collect(target, here)) != STAGED_HASH:
            raise SystemExit(f"Different sources already present at {target}")
    else:
        with TemporaryDirectory(dir=target.parent) as temp:
            staged = Path(temp) / "src"
            for name, data in src.items():
                if name.startswith(("P.", "Q.")):
                    path = staged.joinpath(*name.split(".")).with_suffix(".lean")
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(data)
            if digest(collect(staged, here)) != STAGED_HASH:
                raise SystemExit("Staging failed")
            staged.rename(target)
    print(f"Verified original sources ({actual}) and staged sources ({STAGED_HASH})")


if __name__ == "__main__":
    main()
