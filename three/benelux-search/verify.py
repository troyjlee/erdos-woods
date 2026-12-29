#!/usr/bin/env python3
"""Read a completed filter.cpp transcript and check each smaller endpoint."""

import argparse
import sys
from math import gcd
from pathlib import Path

MAX_B = (1 << 64) - 2
MAX_SIEVE = 5_000_000


def require(condition, why):
    if not condition:
        raise ValueError(why)


def prime_factors(n):
    """Distinct prime factors of positive n by trial division."""
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n


def odd_radical(n):
    r = 1
    for p in prime_factors(n):
        if p != 2:
            r *= p
    return r


def outside(a, b):
    """Remove the entire shared part of b-a, then take its radical."""
    gap = b - a
    support = b * (b + 1)
    while True:
        g = gcd(gap, support)
        if g == 1:
            break
        gap //= g
    # gap is odd since support is even.
    return odd_radical(gap)


def covered(x, y):
    """Every prime dividing x divides y. Assumes 1 <= x,y < 2^64."""
    return pow(y, 64, x) == 0


def smaller(n, primes):
    """All positive c<n supported on exactly primes, without duplicates."""
    if not primes:
        if n > 1:
            yield 1
        return

    def walk(j, c):
        if j == len(primes):
            if c < n:
                yield c
            return
        while c < n:
            yield from walk(j + 1, c)
            c *= primes[j]

    seed = 1
    for p in primes:
        seed *= p
    yield from walk(0, seed)


def read_filter(path, bound):
    require(1 <= bound <= MAX_B, "bound outside 1..2^64-2")
    lines = path.read_text(encoding="ascii").splitlines()
    require(len(lines) >= 2, "truncated transcript")
    require(lines[0] == f"BENELUX 1 {bound}", "bad header or wrong bound")
    footer = lines[-1].split()
    require(len(footer) == 4 and footer[:2] == ["END", str(bound)], "bad footer")
    visited, kept = map(int, footer[2:])
    require(0 <= visited <= bound + 1, "impossible first-stage count")
    require(kept == len(lines) - 2 <= 2 * visited, "candidate count mismatch")
    records = {}
    for line in lines[1:-1]:
        r, n, i = map(int, line.split())
        require(i in (0, 1) and 1 <= n - i <= bound, "invalid orientation")
        require(1 <= r < 1 << 21 and 2 * r**3 < n, "invalid r")
        primes = list(prime_factors(r))
        rem = n
        if n % 2 == 0:
            primes.append(2)
        rad = 1
        for p in primes:
            require(rem % p == 0, "wrong support")
            while rem % p == 0:
                rem //= p
            if p != 2:
                rad *= p
        require(rad == r and rem == 1, "wrong odd radical")
        require((n, i) not in records, "duplicate orientation")
        records[n, i] = primes
    return visited, records


def verify(records):
    comparisons = 0
    matches = set()
    for (n, i), primes in records.items():
        b = n - i
        other = b + 1 - i
        for c in smaller(n, primes):
            a = c - i
            if a < 1:
                continue
            comparisons += 1
            d = a + 1 - i
            if covered(d, other) and covered(other, d):
                matches.add((a, b))
    return comparisons, matches


def direct_check(bound, visited, records):
    """Compute all odd radicals without the C++ pruning or smooth iteration."""
    require(bound <= MAX_SIEVE, "--sieve only supports B <= 5000000")
    rad = [1] * (bound + 2)
    for p in range(3, bound + 2, 2):
        if rad[p] == 1:
            for k in range(p, bound + 2, p):
                rad[k] *= p
    total = sum(2 * rad[n] ** 3 < n for n in range(1, bound + 2))
    require(total == visited, "wrong number of enumerated endpoints")
    mandatory = set()
    for b in range(2, bound + 1):
        for i in (0, 1):
            r, q = rad[b + i], rad[b + 1 - i]
            if 2 * r**3 < b + i and 2 * r * (r + 2) * q < b:
                mandatory.add((b + i, i))
    require(mandatory <= records.keys(), f"lost rows: {mandatory - records.keys()}")
    return len(mandatory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("file", type=Path)
    parser.add_argument("--sieve", action="store_true", help="cross-check B <= 5000000")
    args = parser.parse_args()
    visited, records = read_filter(args.file, args.bound)
    if args.sieve:
        count = direct_check(args.bound, visited, records)
        print(f"direct sieve agrees, mandatory rows={count}")
    comparisons, matches = verify(records)
    print(f"B={args.bound} visited={visited} retained={len(records)} "
          f"comparisons={comparisons} matches={len(matches)}")
    violations = 0
    for a, b in sorted(matches):
        f = outside(a, b)
        r = min(odd_radical(b), odd_radical(b + 1))
        print(f"a={a} b={b} F={f} min_odd_radical={r}")
        if f > r:
            violations += 1
    print(f"violations={violations}")
    return int(bool(violations))


if __name__ == "__main__":
    sys.exit(main())
