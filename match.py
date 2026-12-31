"""Build the comparison for triples from the two Lean projects.

Run the four-term build and the three-term Lake targets listed in the
README first. This script rebuilds the files in Match/ and verifies their
conclusions against Match/Reference.lean.
"""

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
LIB = Path(".lake/build/lib/lean")
OUT = ROOT / ".lake/match"
LEAN = ["lean", "-j2", "-s65536"]


def environment():
    four = ROOT / LIB
    three = ROOT / "three" / LIB
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    deps = [ROOT / ".lake/packages" / p["name"] / LIB for p in manifest["packages"]]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [OUT, four, three, *deps]))
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    if "5045d0056413266e57c625dcd7c365b10e377c52" not in version:
        raise SystemExit(f"Unexpected Lean revision {version}")
    required = [
        three / "Three/BeneluxMassHeight.olean",
        three / "Three/BeneluxMatchHeight.olean",
        three / "Three/BeneluxSmallMultiplier.olean",
        three / "Three/BeneluxFourteenHeight.olean",
        three / "Three/BeneluxFifteenHeight.olean",
        three / "Three/BeneluxQuarticDefect.olean",
        three / "Three/BeneluxEndpointSeven.olean",
        three / "Three/BeneluxTenthWindow.olean",
        three / "Three/BeneluxTripleParity.olean",
        three / "Three/BeneluxQuarticCandidate.olean",
        three / "Three/BeneluxQuarticNineScan.olean",
        three / "Three/BeneluxLocatorHalf.olean",
        three / "Three/BeneluxLocatorSeventh.olean",
        three / "Three/BeneluxFifth.olean",
        three / "Three/BeneluxThird.olean",
        three / "Three/BeneluxBoundary.olean",
        three / "Three/BeneluxTenCap.olean",
        three / "Three/BeneluxHighSigns.olean",
        three / "Three/BeneluxHighParity.olean",
        three / "Three/BeneluxConcentrationBand.olean",
        three / "Three/BeneluxConcentrationFar.olean",
        three / "Three/BeneluxConcentratedOrderPower.olean",
        three / "Three/BeneluxConcentrationCofactor.olean",
        three / "Three/BeneluxConcentrationEndpoint.olean",
        three / "Three/BeneluxConcentrationOrbit.olean",
        three / "Three/BeneluxConcentrationLong.olean",
        three / "Three/BeneluxConcentrationCube.olean",
        three / "Three/BeneluxConcentrationFourth.olean",
        four / "FourBound.olean",
    ]
    for path in required:
        if not path.is_file():
            raise SystemExit(f"Missing {path}. Build the prerequisite projects in the README.")
    return env


def build(env):
    files = {p.stem: p for p in (ROOT / "Match").glob("*.lean")}
    imports = re.compile(r"^import Match\.(\w+)", re.MULTILINE)
    deps = {name: imports.findall(p.read_text()) for name, p in files.items()}
    (OUT / "Match").mkdir(exist_ok=True, parents=True)
    for name in TopologicalSorter(deps).static_order():
        path = files[name].relative_to(ROOT)
        print(f"Checking {path}", flush=True)
        subprocess.run([*LEAN, "-o", OUT / path.with_suffix(".olean"), path],
                       cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="replay from an empty kernel")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true", help="use existing proof objects")
    mode.add_argument("--build-only", action="store_true", help="compile without replaying")
    args = parser.parse_args()
    env = environment()
    if not args.verify_only:
        build(env)
    if not args.build_only:
        cmd = [*LEAN, "--run", "VerifyMatch.lean"]
        if args.full:
            cmd.append("--full")
        subprocess.run(cmd, cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
