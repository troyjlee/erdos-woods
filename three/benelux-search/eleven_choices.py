#!/usr/bin/env python3
"""Recompute the endpoint hints for the simultaneous eleventh-power check.

The only hints to Lean are the endpoint bits. The prime factorization and
the residue checks are verified in Lean. This script does an independent
direct search over divisors.
"""

import argparse
from itertools import product
from math import prod
from pathlib import Path

START, STOP, WIDTH, PAGE = 1001, 65536, 100, 5400
NS = "ErdosWoods.Three.Benelux.Dividing.Ends.Eleven"


def factors(n):
    if n % 4 == 2:
        n //= 2
    data = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        if e:
            data.append((p, e))
        p += 1
    if n > 1:
        data.append((n, 1))
    return data


def choice(center):
    if center == 1023:
        return False
    candidates = []
    for sign in (-1, 1):
        data = factors(center + sign)
        candidates.append((prod(10 * e + 1 for _, e in data), data, sign))
    for _, data, sign in sorted(candidates):
        q = center * (center - sign) // 2
        powers = [[p**i for i in range(10 * e + 1)] for p, e in data]
        if all(u == 1 or u % q != 1 for u in map(prod, product(*powers))):
            return sign > 0
    raise ValueError(f"no usable endpoint at center {center}")


def join(terms):
    if len(terms) == 1:
        return terms[0]
    m = len(terms) // 2
    return f"(Checked.join {join(terms[:m])}\n    {join(terms[m:])})"


def page(start, stop):
    source = [
        "import Three.BeneluxElevenScan", "",
        f"/-! # Checked endpoint choices for {start} ≤ X < {stop}, excluding 1023 -/", "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 24000",
        "set_option maxHeartbeats 5000000",
        f"namespace {NS}", "",
    ]
    terms = []
    for x in range(start, stop, WIDTH):
        k = min(stop - x, WIDTH)
        mask = sum(choice(x+i) << i for i in range(k))
        source.append(f"private theorem rows{x} : batch {x} {mask} {k}=true := by decide +kernel")
        terms.append(f"(chunk rows{x})")
    source.extend(["", f"theorem through{stop} : Checked {start} {stop} :=",
                   f"  {join(terms)}", "", f"#print axioms through{stop}", f"end {NS}", ""])
    return "\n".join(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?",
                        default=Path(__file__).resolve().parents[1] / "Three")
    parser.add_argument("--write", action="store_true", help="regenerate the Lean pages")
    args = parser.parse_args()
    for i, start in enumerate(range(START, STOP, PAGE), 1):
        target = args.directory / f"BeneluxElevenScan{i}.lean"
        data = page(start, min(STOP, start+PAGE))
        if args.write:
            target.write_text(data)
        elif data != target.read_text():
            raise ValueError(f"mismatch at {target}")
    verb = "Generated" if args.write else "Verified"
    print(f"{verb} {i} pages for {STOP-START-1} centers (excluding 1023).")


if __name__ == "__main__":
    main()
