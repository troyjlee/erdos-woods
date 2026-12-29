#!/usr/bin/env python3
"""Small, independent cross-checks. Run test.py with the compiled filter path."""

import argparse
from pathlib import Path
import subprocess
import tempfile

import verify as v


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("filter", type=Path)
    args = parser.parse_args()
    program = str(args.filter.resolve())
    for bad in ("", "-1", "0", "123x", str(v.MAX_B + 1), str(v.MAX_B + 2)):
        result = subprocess.run([program, bad], capture_output=True)
        v.require(result.returncode == 2, f"accepted bad bound {bad}")

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "filter.txt"
        for bound in (1, 2, 7, 8, 511, 512, 2399, 2400, 1_000_000):
            with path.open("wb") as out:
                subprocess.run([program, str(bound)], stdout=out, check=True)
            visited, records = v.read_filter(path, bound)
            v.direct_check(bound, visited, records)
            _, matches = v.verify(records)
            v.require(matches == ({(2, 8)} if bound >= 8 else set()), "wrong match")
            if bound == 512:
                v.require((512, 0) in records, "missing n=B row")
            if bound == 2400:
                v.require((2401, 1) in records, "missing n=B+1 row")
        text = path.read_text(encoding="ascii")
        for broken in [text.replace("BENELUX 1 ", "BENELUX 0 "),
                       text[:text.index("END")],
                       text.replace("END ", "1 8 0\nEND ")]:
            path.write_text(broken, encoding="ascii")
            try:
                v.read_filter(path, 1_000_000)
            except ValueError:
                continue
            raise AssertionError("accepted invalid transcript")

    # Exercise the final support test on pairs outside the candidate region.
    for a, b, primes in [(75, 1215, [3, 5]), (6, 48, [2, 3])]:
        v.require((a, b) in v.verify({(b, 0): primes})[1], "missed known pair")
        v.require(v.outside(a, b) == 1, "wrong F on known pair")
    v.require(v.outside(37, 100) == 21, "wrong squarefree product")
    v.require(v.outside(52, 100) == 3, "failed to strip shared prime powers")
    v.require(v.covered(2**63, 2) and not v.covered(2**63, 3), "64-bit support")
    v.require(v.covered(2**64 - 1, 2**64 - 1), "failed at uint64 max")
    v.require(set(v.smaller(100, [2, 3])) ==
              {n for n in range(1, 100) if list(v.prime_factors(n)) == [2, 3]},
              "smaller endpoint generator mismatch")
    print("All checks passed.")


if __name__ == "__main__":
    main()
