# A lower bound on the larger start of a three-term match

For $0<y\le 2^{56}$ the radical of $y(y+1)(y+2)$ is at least $y$.
Consequently, if $x<y$ are natural numbers and $x+i,y+i$ have identical
sets of prime factors for $i=0,1,2$, then $y>2^{56}$. This is a finite
restriction on a possible counterexample to length three.

## Build

This is a Lean 4.34.1 project. With Python 3.11 or newer and Elan, run

```sh
lake exe cache get
python3 -I build.py -j4
```

The second command compiles the source files, then checks the three
theorems against [independent statements](Reference.lean) by replaying
their dependencies in an empty Lean kernel. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. Expect several hours of
kernel reduction. Run the same command again to resume an interrupted
build. Use `-j1` or `-j2` to reduce concurrent memory use.
Afterwards, import `Large` and use `ErdosWoods.Three.larger_gt`,
`ErdosWoods.Three.larger_start` and `ErdosWoods.Three.radical_through_56`.
The [final deduction](src/Large.lean) allows zero as a start.

## How the proof works

Choose an entry $m$ whose radical $s$ is smallest. Write $P$ for
the product of the three radicals. Only the prime two can appear in
two entries, so $P\le 2\operatorname{rad}(y(y+1)(y+2))$.
For $y\ge7$ it suffices to show $P\ge 2m$. This is immediate when
$s^3\ge 2m$. Otherwise $2\le s\le 524288$. Every prime of $m$ divides
$s$, so it suffices to enumerate multiples of $s$ obtained by increasing
the exponents of its primes, up to $2^{56}+2$.

* [Rows.lean](src/Large/Rows.lean) proves completeness of the enumeration.
  A failed fuel check returns false. Generation only partitions the search.
* [ScreenCompute.lean](src/Large/ScreenCompute.lean) tests all three
  placements of $m$. It first uses a product of primes through 3600.
  When necessary it uses the product through 524288.
  [Wheel.lean](src/Large/Wheel.lean) proves the large product correct.
* [Final.lean](src/Large/Final.lean) proves the fallback estimates.
  After removing the powers of the small primes, a quotient below
  $2^{57}$ with a repeated factor can only be a prime square.
  Residue tests only rule out squares.
* [ScreenChecks.lean](src/Large/ScreenChecks.lean) joins 128 pages of
  kernel computations. [Bound.lean](src/Large/Bound.lean) proves
  the radical bound from those checks and supplies the contradiction
  with divisibility by the difference of two positive matching starts.

The least-radical search follows the idea used for the $10^{15}$ range
in [Mingze Gao's Sol850 project](https://github.com/JonahGao786/erdos-woods-lean/blob/52ae783c03156ce69982fb866ed52228b8ebf476/Sol850/Sol850/Small.lean).
This implementation reuses the four-term project's screening lemmas.
It depends only on Mathlib and its dependencies. No spectral input is
needed. The Erdős–Woods Lean project is directed by Troy Lee, with this
formalization developed by OpenAI Codex.
