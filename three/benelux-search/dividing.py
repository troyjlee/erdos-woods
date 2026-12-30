#!/usr/bin/env python3
"""Find simultaneous congruence obstructions for dividing triples.

By default reproduce the 998 certificate rows in BeneluxLiftTable.lean.
Use --rows to print rows for another interval. Larger intervals also need
a corresponding proof of coverage for the divisor lists in Lean.
"""

import argparse
import json
import re
from functools import lru_cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path

TABLE = Path(__file__).resolve().parents[1] / "Three" / "BeneluxLiftTable.lean"


@lru_cache(maxsize=4096)
def primes(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def classes(n):
    """All squarefree divisors of n, including 1."""
    result = [1]
    for p in primes(n):
        result += [p * d for d in result]
    return result


def closure(n, modulus):
    """Residues of n*z^2 for z with all prime divisors in n."""
    values = {n % modulus}
    queue = list(values)
    while queue:
        u = queue.pop()
        for p in primes(n):
            v = u * p * p % modulus
            if v not in values:
                values.add(v)
                queue.append(v)
    return values


def code(modulus, sets):
    masks = [sum(1 << r for r in s) for s in sets]
    return modulus + (sum(m << (i * modulus) for i, m in enumerate(masks)) << 10)


def survivors(candidates, sets, m):
    # Shift all three sets to residues of y.
    allowed = [{d: {(d * v - i) % m for v in sets[i]} for d in ds}
               for i, ds in enumerate(map(set, zip(*candidates)))]
    return [(a, b, c) for a, b, c in candidates
            if allowed[0][a] & allowed[1][b] & allowed[2][c]]


def search(x, limit=1023):
    """Keep the first modulus that rejects each possible triple of classes."""
    todo = [(a, b, c) for a, b, c in product(*(classes(x + i) for i in range(3)))
            if len({a, b, c}) == 3 and gcd(a, c) == 1]
    row = []
    for m in range(2, limit + 1):
        if not todo:
            break
        sets = [closure(x + i, m) for i in range(3)]
        remaining = survivors(todo, sets, m)
        if len(remaining) < len(todo):
            row.append(code(m, sets))
            todo = remaining
    # The table includes a redundant check modulo 8 if a pair of
    # noncoprime endpoint classes survives the chosen moduli. Lean can
    # already discard these classes by the gcd of the two endpoints.
    extra = [(a, b, c) for a, b, c in product(*(classes(x + i) for i in range(3)))
             if len({a, b, c}) == 3 and gcd(a, c) != 1]
    for packed in row:
        if not extra:
            break
        m = packed % 1024
        sets = [closure(x + i, m) for i in range(3)]
        extra = survivors(extra, sets, m)
    if extra:
        row.append(code(8, [closure(x + i, 8) for i in range(3)]))
    return row, todo


def verify():
    text = TABLE.read_text(encoding="utf-8")
    chunks = re.findall(r"private def rows(\d+) : List \(List ℕ\) := (\[.*?\])\n\n", text, re.S)
    x = 2
    largest = (0, 0)
    for start, block in chunks:
        if int(start) != x:
            raise ValueError(f"Expected chunk at {x}, found {start}")
        for saved in json.loads(block):
            row, pending = search(x)
            if pending or saved != row:
                raise ValueError(f"Certificate mismatch at x={x}")
            largest = max([largest] + [(value % 1024, x) for value in row])
            x += 1
    if x != 1000:
        raise ValueError(f"Expected to finish at 1000, stopped at {x}")
    m, start = largest
    print(f"All {x-2} rows agree. Largest modulus {m} at x={start}.")


def extended():
    """Exploratory run outside the interval certified in Lean.

    First try larger moduli built from the three supports. For a
    surviving class b in the center, y+1 is square if (x+1)*b is
    square. Shared.square_center_primes then requires two distinct
    odd primes in x, using the size bound Shared.cubic_gap.
    """
    extra = []
    for x in range(1000, 10000):
        _, pending = search(x)
        if pending:
            extra.append((x, pending))
    print(f"{len(extra)} starts remain with moduli up to 1023.")
    residual = []
    for x, todo in extra:
        moduli = {m for n in (x, x + 1, x + 2) for p in primes(n)
                  for m in (p, n, 2*p, 3*p, 4*p, 5*p, 7*p) if m > 1023}
        for m in sorted(moduli):
            todo = survivors(todo, [closure(x + i, m) for i in range(3)], m)
            if not todo:
                break
        if todo:
            residual.append((x, todo))
    print(f"{len(residual)} starts remain after the larger support-based moduli.")
    unresolved = []
    for x, todo in residual:
        if len([p for p in primes(x) if p != 2]) < 2:
            todo = [(a, b, c) for a, b, c in todo
                    if isqrt((x + 1) * b) ** 2 != (x + 1) * b]
        if not todo:
            print(f"Square center rules out the remaining classes at x={x}.")
            continue
        for m in range(1024, 10000):
            todo = survivors(todo, [closure(x + i, m) for i in range(3)], m)
            if not todo:
                print(f"Modulus {m} rules out the remaining classes at x={x}.")
                break
        if todo:
            unresolved.append((x, todo))
    if unresolved:
        raise ValueError(f"Surviving starts and classes: {unresolved}")
    print("No survivors for 1000 <= x < 10000 in this Python search.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--extended", action="store_true",
                       help="run the separate exploratory search for 1000 <= x < 10000")
    group.add_argument("--rows", type=int, nargs=2, metavar=("START", "STOP"),
                        help="search START <= x < STOP and print JSON lines")
    args = parser.parse_args()
    if args.extended:
        extended()
        return
    if args.rows is None:
        verify()
        return
    start, stop = args.rows
    if not 2 <= start < stop:
        parser.error("expected 2 <= START < STOP")
    for x in range(start, stop):
        masks, pending = search(x)
        print(json.dumps({"x": x, "masks": masks, "unresolved": pending}))


if __name__ == "__main__":
    main()
