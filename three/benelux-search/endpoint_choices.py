#!/usr/bin/env python3
"""Reproduce and audit the one-endpoint choices in BeneluxEndsScan1–8.

The only input to the Lean proof is a bit per center. Lean checks the
selected endpoint directly, without using this code or the cost estimates.
"""

import argparse
import re
from itertools import product
from math import prod
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "Three"
START, STOP, WIDTH = 1000, 32000, 100
ROW = re.compile(r"^private theorem rows(\d+) : batch (\d+) (\d+) (\d+)=true", re.M)


def factors(n):
    """Factor the endpoint after halving it when its quotient is forced odd."""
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
    # Break ties by the factor lists, then prefer the left endpoint.
    candidates = []
    for sign in (-1, 1):
        data = factors(center + sign)
        cost = prod(9 * e + 1 for _, e in data)
        candidates.append((cost, data, sign))
    return min(candidates)


def audit(center, data, sign):
    modulus = center * (center - sign)
    powers = [[p**i for i in range(9 * e + 1)] for p, e in data]
    for terms in product(*powers):
        u = prod(terms)
        if 1 < u < 2**71 and (2 * u - 2) % modulus == 0:
            raise ValueError(f"survivor at center {center}, endpoint {center + sign}, quotient {u}")


def read_rows():
    for k in range(1, 9):
        src = (SOURCE / f"BeneluxEndsScan{k}.lean").read_text(encoding="utf-8")
        for row in ROW.findall(src):
            yield tuple(map(int, row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="print the starts and masks")
    parser.add_argument("--audit", action="store_true", help="also test all selected divisors")
    args = parser.parse_args()
    expected = []
    total = 0
    for start in range(START, STOP, WIDTH):
        mask = 0
        for i in range(WIDTH):
            center = start + i
            cost, data, sign = choice(center)
            total += cost
            if sign == 1:
                mask |= 1 << i
            if args.audit:
                audit(center, data, sign)
        expected.append((start, start, mask, WIDTH))
        if args.rows:
            print(start, mask)
    if not args.rows:
        if list(read_rows()) != expected:
            raise ValueError("the computed choices differ from the Lean rows")
        print(f"Matched {len(expected)} masks covering {STOP - START} centers.")
        if args.audit:
            print(f"Tested {total} divisors with no survivors.")


if __name__ == "__main__":
    main()
