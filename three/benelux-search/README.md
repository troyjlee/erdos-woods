# Searching for exceptions to an odd-radical inequality

This is a **finite computational check**. It is separate from the Lean proofs.
The search covers pairs of positive integers $a<b\le B$ whose prime supports
agree at both positions, meaning

$$
 P(a)=P(b),\qquad P(a+1)=P(b+1).
$$

Write $R(n)$ for the product of the **odd** primes in $P(n)$, each counted
once. Let $F(a,b)$ be the product of the distinct primes of $b-a$ that do
not divide $b(b+1)$. Empty products are 1. The search targets only violations of

$$
 F(a,b)\le\min\{R(b),R(b+1)\}.
$$

Many matching pairs do not enter this search. The reported match count
therefore cannot be used as a census of Benelux pairs.

## Running the check

Use a C++20 compiler with 32-bit unsigned int and a 64-bit unsigned integer
type, and Python 3.9 or newer. Both programs use only standard libraries.
From this directory, try the regression tests and a small run first.

```sh
c++ -std=c++20 -O3 filter.cpp -o filter
python3 -B test.py ./filter
./filter 1000000 > small.txt
python3 verify.py 1000000 small.txt --sieve
```

Then run the full check. The argument is the inclusive upper bound on
$b$, given in decimal. Use exactly the same bound in both programs.

```sh
./filter 1000000000000000000 > candidates.txt &&
python3 verify.py 1000000000000000000 candidates.txt
```

The filter is single-threaded. The run above took about 92 seconds on
one Apple silicon machine. Its transcript had the following SHA-256 under
Unix line endings.

```text
69103d4ce2fa0bdff1a5a02bf66e1dc062d033c93ee4d298f8d9ae1fff366ee4
```

The output of the Python check was

```text
B=1000000000000000000 visited=255541013 retained=323 comparisons=1134489 matches=1
a=2 b=8 F=1 min_odd_radical=1
violations=0
```

The largest supported bound, $B=2^{64}-2$, was also checked. The filter
took about seven minutes on one core. Restricting its retained rows to
$b\le 10^{18}$ gave exactly the earlier transcript's rows.

```sh
./filter 18446744073709551614 > max.txt &&
python3 verify.py 18446744073709551614 max.txt
```

The [saved transcript](rows64.txt) can be checked with
`python3 verify.py 18446744073709551614 rows64.txt`. Compare it with the
regenerated file using `cmp rows64.txt max.txt`. Its SHA-256 under Unix line endings was

```text
530ee58f60bbd1167f3d09a61b500806031ef1dac96b0feba545bb75abb50178
```

The Python check reported

```text
B=18446744073709551614 visited=870070026 retained=394 comparisons=1592556 matches=1
a=2 b=8 F=1 min_odd_radical=1
violations=0
```

The verifier exits successfully only after a complete parse with no violation.
A transcript starts with `BENELUX 1 B` and contains rows `r n i`. It ends with
`END B visited retained`. The verifier checks the bound, row counts, odd
radicals, and uniqueness of the oriented rows. A missing or truncated footer
is an error. Reproduce the C++ pass to check completeness. The small
`--sieve` check independently verifies completeness of the filter through
the requested bound, up to 5,000,000.

## Why the search covers every possible violation

1. Every prime of $b(b+1)$ divides $b-a$ by the support equalities.
   Write $r\le q$ for the two odd radicals. Their product times 2 is
   the radical of $b(b+1)$. The outside product $F$ is odd and coprime to
   $2rq$. Consequently $2rqF\mid b-a$. A violation has
   $F\ge r+2$, so

   $$
   2r^3 < 2r(r+2)q \le b-a \le b-1.
   $$

2. Take $i\in\{0,1\}$ with $n=b+i$ and $r=R(n)$. Let
   $m=b+1-i$. Since $2r^3<n$, the filter can enumerate odd squarefree
   $r$ first. For each such $r$, start at $r$, multiply by all
   combinations of extra powers of its primes, then insert arbitrary
   powers of 2. Keep exactly those $n$ with $2r^3<n\le B+1$.
   This generates each such integer once, including powers of 2 at $r=1$.
   The count is `visited`. Both orientations are tested when $b=n-i\le B$.

3. A necessary condition for that orientation is
   $$
     R(m)\le K=\left\lfloor\frac{b-1}{2r(r+2)}\right\rfloor .
   $$
   After removing powers of 2 from $m$, trial division strips each odd prime
   factor completely and divides the remaining integer budget by that prime
   once, rounding down. Thus the residual $x$ must have radical at most
   the remaining budget $k$. If $x\le k$ the filter keeps the row.
   For $x>k$, let $p$ bound the remaining prime factors from below.

   * If $p^2>x$, then $x$ is 1 or prime and cannot fit.
   * If $p^2>k$, two distinct primes cannot fit. The residual must be a
     prime power of exponent at least two.
   * At the trial limit $p=2^{22}$ the residual has at most two prime
     factors with multiplicity since $p^3>2^{64}-1$. If these factors
     are distinct its radical equals $x>k$. Only a square could fit.

   In the last two cases the filter conservatively retains every perfect
   power. A perfect power with exponent greater than 1 has a prime
   exponent representation $x=h^e$ with $e<64$ and $h\ge p$.
   The prime exponent list, square residues modulo 256, and residues for
   odd exponents are generated at startup. A residue test only rules out
   impossible powers. The remaining powers are checked by integer binary
   search. A retained power can still exceed the budget. This explains
   why $(2,8)$ can survive the filter. The count of oriented rows is
   `retained`.

4. For every retained row, Python enumerates all $c=a+i<n$ with
   $P(c)=P(n)$ by starting at the radical of $n$ and multiplying by
   powers of its own primes. The count of positive $a=c-i$ tested is
   `comparisons`. To compare the remaining endpoints use
   $P(x)\subseteq P(y)\iff x\mid y^{64}$ in this range. Indeed every
   exponent in $x<2^{64}$ is less than 64. Check both directions by
   modular powering. For each distinct match, remove all shared primes
   from the gap by repeated gcd with $b(b+1)$, then factor the residual
   by trial division to compute $F$ exactly.

## Integer bounds and validation

* The permitted range is $1\le B\le 2^{64}-2$. The filter visits
  $B+1$ when eligible. For $i=0$ it checks $n\le B$ before adding 1.
  All generated $n$ exceed 2, keeping the subtraction positive.
  The outer loop has $r<2^{21}$, so $2r^3+1$ fits in 64 bits.
  Recursive multiplications check the quotient bound before multiplying.
  The first allowed power of 2 is found by bit width, with guards on
  the shift and the product.
* The only arithmetic that intentionally wraps is unsigned modular
  inversion and its divisibility test. For odd $p$, let $u$ be its
  inverse modulo $2^{64}$. Six Newton iterations starting at 1 suffice
  and each inverse is checked. If
  $y=xu\bmod 2^{64}$ and $y\le\lfloor(2^{64}-1)/p\rfloor$,
  then $py$ fits and is congruent to $x$, hence equals $x$.
  Conversely an exact quotient satisfies this test.
* Power comparison uses integer bounds only. The square search has
  exclusive upper endpoint at most $2^{32}$. For other powers each
  multiplication checks against the target divided by the base. The
  verifier uses Python integers without fixed-width arithmetic.
* The direct sieve computes every odd radical through $B+1$, checks the
  visited count, and checks that for every generated integer, all orientations meeting
  the budget survive. At $B=5{,}000{,}000$ it found 14 mandatory rows among 25
  retained. The tests include a required row at $n=B$ for $B=512$
  and at $n=B+1$ for $B=2400$, known pairs, malformed transcripts,
  and invalid bounds. These tests help detect implementation errors.
  They provide no conclusion beyond the finite bound searched.
