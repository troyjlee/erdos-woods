"""Check the experimental scan with a second enumeration of the same filters."""

from collections import Counter, defaultdict
from math import gcd
from runpy import run_path
from pathlib import Path

scan = run_path(str(Path(__file__).with_name("scan.py")))


def prime_powers(n):
    """List the maximal prime powers of n, one prime at a time."""
    for p in range(2, n + 1):
        if n == 1:
            return
        if n % p:
            continue
        m = 0
        while n % p == 0:
            n //= p
            m += 1
        yield p, m


def reference(e):
    """Use partial products and the original inequalities, without root bounds."""
    square = e == 2
    for a in range(2, 233 if square else 3531):
        for i in range(1, 6 if square else 11):
            # A multiplier of 5 or 10 already makes both alternatives
            # impossible using just the lower quotient bound.
            if square:
                short = (a*i)**85 < 2**(193 + 2*91)
                high_factor = a**85 * i**337
            else:
                short = (a*a*i)**128 < 2**(2*414 + 3*137)
                high_factor = a**128 * i**505

            def possible(d):
                if square:
                    return (short and d*i**42 < 2**91) or high_factor*d**6 < 2**710
                return (short and d*d*i**42 < 2**137) or high_factor*d**21 < 2**1603

            if not possible(1):
                break
            products = [1]
            for p, m in prime_powers(a):
                extended = []
                for d in products:
                    for _ in range(41*m + 1):
                        if not possible(d):
                            break
                        extended.append(d)
                        d *= p
                products = extended
            for d in products:
                r = a**42 // d
                value = a**(e-1) * r**e * i
                residual = d**(e-1) * i**42
                if square:
                    keep = (2**47 <= value < 2**654 and
                            (value*residual**8 < 2**710 or
                             (value < 2**193 and residual < 2**91)))
                else:
                    keep = (2**114 <= value < 2**1495 and
                            (value*residual**12 < 2**1603 or
                             (value < 2**414 and residual < 2**137)))
                if keep:
                    yield a, a*r, value


def check():
    tables = []
    for e in (2, 3):
        rows = list(reference(e))
        if Counter(rows) != Counter(scan["candidates"](e)):
            raise ValueError(f"Different row lists at exponent {e}")
        print(f"Matched all {len(rows)} rows at exponent {e}", flush=True)
        grouped = defaultdict(list)
        for a, m, value in rows:
            grouped[a].append((m, value))
        tables.append(grouped)
    left, right = tables

    # Evaluate the congruences in the form in Search43.boxes.
    pairs = close = 0
    for d in (1, 2):
        for a, xs in left.items():
            for c, ys in right.items():
                if gcd(a, c) != 1:
                    continue
                eligible = [v for _, v in ys if d*v % a == d**3 % a]
                if not eligible:
                    continue
                for m, k in xs:
                    if d*k % c != d**2 % c and (d*k + d**2) % c != 0:
                        continue
                    pairs += len(eligible)
                    for v in eligible:
                        if k**2 > 4*v:
                            continue
                        close += 1
                        center = v // k
                        # Is a multiple of m in [center-7, center+7]?
                        if (center + 7) // m > (center - 8) // m:
                            raise ValueError(f"Survivor at {(d, a, c, k, v)}")
    print("Mixed pairs and pairs passing the size test", pairs, close)
    if (pairs, close) != (5468116, 2629331):
        raise ValueError("Unexpected pair counts")


if __name__ == "__main__":
    check()
