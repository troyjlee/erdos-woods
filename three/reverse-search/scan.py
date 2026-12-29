#!/usr/bin/env python3
"""Explore the proposed reverse-43 quotient test using integer arithmetic."""

from collections import defaultdict
from itertools import count
from math import gcd


def floor_root(value, power):
    """Largest nonnegative integer with its given power at most value."""
    lo, hi = 0, 1 << ((value.bit_length() + power - 1) // power)
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid**power <= value:
            lo = mid
        else:
            hi = mid
    return lo


def factor_power(base):
    """Return the prime factorization of base**41."""
    factors = []
    p = 2
    while p * p <= base:
        exponent = 0
        while base % p == 0:
            base //= p
            exponent += 1
        if exponent:
            factors.append((p, 41 * exponent))
        p += 1
    if base > 1:
        factors.append((base, 41))
    return factors


def divisors(factors, cap):
    if not factors:
        yield 1
        return
    p, exponent = factors[0]
    power = 1
    for _ in range(exponent + 1):
        if power > cap:
            break
        for rest in divisors(factors[1:], cap // power):
            yield power * rest
        power *= p


def candidates(e):
    """Yield base, known divisor of the smaller entry and forward quotient."""
    if e == 2:
        last, lower, upper = 232, 47, 654
        short, residual, power, total = 193, 91, 8, 710
    elif e == 3:
        last, lower, upper = 3530, 114, 1495
        short, residual, power, total = 414, 137, 12, 1603
    else:
        raise ValueError("Expected a square or a cube")

    for base in range(2, last + 1):
        factors = factor_power(base)
        numerator = base ** (43 * e - 1)
        for multiplier in count(1):
            # For divisor d the quotient is n/d**e and the residual
            # is t*d**(e-1). Both caps decrease with the multiplier.
            n = numerator * multiplier
            t = multiplier**42
            high = floor_root((2**total - 1) // (n * t**power),
                              power * (e - 1) - e)
            low = floor_root((2**residual - 1) // t, e - 1)
            if n >= 2**short * low**e:
                low = 0
            cap = max(high, low)
            if cap == 0:
                break
            for d in divisors(factors, cap):
                quotient = n // d**e
                if not 2**lower <= quotient < 2**upper:
                    continue
                if d > high and (d > low or quotient >= 2**short):
                    continue
                yield base, base**43 // d, quotient


def scan():
    squares, cubes = defaultdict(list), defaultdict(list)
    for a, modulus, k in candidates(2):
        squares[a].append((k, modulus, (k*k + 3) // 4))
    for c, _, ell in candidates(3):
        cubes[c].append(ell)
    print("Square rows", sum(map(len, squares.values())))
    print("Cube rows", sum(map(len, cubes.values())))

    pairs = close = hits = 0
    for a, left in squares.items():
        half_a = a // gcd(a, 2)
        for c, right in cubes.items():
            if gcd(a, c) != 1:
                continue
            half_c = c // gcd(c, 2)
            adjacent, endpoints = [], []
            for ell in right:
                residue = ell % a
                if residue == 1:
                    adjacent.append(ell)
                if (residue - 4) % half_a == 0:
                    endpoints.append(ell)
            if not adjacent and not endpoints:
                continue
            for k, modulus, minimum in left:
                residue = k % c
                near = residue in (1, c - 1)
                far = (residue - 2) % half_c == 0 or (residue + 2) % half_c == 0
                for gap, valid, rows in ((1, near, adjacent), (2, far, endpoints)):
                    if not valid:
                        continue
                    pairs += len(rows)
                    for ell in rows:
                        if ell < minimum:
                            continue
                        close += 1
                        if (ell // k + 7) % modulus <= 14:
                            hits += 1
                            print("Candidate (gap, A, C, K, L)", (gap, a, c, k, ell))
    print("After congruences", pairs)
    print("After the size test", close)
    print("After the remainder test", hits)
    return hits


if __name__ == "__main__":
    raise SystemExit(1 if scan() else 0)
