# Four consecutive prime supports determine the start

This is a standalone Lean 4.34.1 project for the length-four
Erdős–Woods upper bound. The main result in `src/FourBound.lean` is

```lean
theorem ErdosWoods.four_explicit :
    ∀ x y : ℕ, (∀ i < 4, (x + i).primeFactors = (y + i).primeFactors) → x = y
```

The quantifiers include zero. Lean's `Nat.primeFactors 0` is empty.
In the divisibility formulation every prime divides zero, so
[Applications.lean](Applications.lean) treats this case separately.
For every positive integer $y$ the project also proves the stronger inequality
$y^{1001}<\operatorname{rad}(y(y+1)(y+2)(y+3))^{1000}$
as `ErdosWoods.four_radical`.

## Verify from source

Use Python 3.11 or later and [Elan](https://github.com/leanprover/elan).
From this directory run

```sh
lake exe cache get
python3 -I build.py
```

Only Mathlib and its pinned dependencies come from the Lake cache.
The script compiles the proof and its other dependencies from the
included sources. It runs at most two Lean compilers at once by default.
Use `-j1` to reduce memory use. Expect a long build. To resume after an
interruption, repeat the second command. Logs for individual modules are
under `.lake/four-logs/`.

The default build ends by running [VerifyFour.lean](VerifyFour.lean).
It imports [Reference.lean](Reference.lean) and the proof in separate
environments. The reference statements use just Mathlib's natural numbers
and finite sets. The verifier follows the five theorem proofs, rejects
unsafe or partial dependencies, checks each axiom against the reference
environment, and replays the dependency closure in an empty Lean kernel.
It then asks that kernel to accept each theorem at its reference type.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 -I build.py --verify-only` to repeat just this check.
Use `python3 -I build.py --rebuild` to recompile every module in `src/`
and repeat the verification. The examples and extensions in the root
directory can be checked separately with the commands below.

## Use the result

After the build, put the following in `Example.lean` and run
`lake env lean Example.lean`.

```lean
import FourBound

example {x y : ℕ} (h : ∀ i < 4, (x+i).primeFactors = (y+i).primeFactors) :
    x = y := ErdosWoods.four_explicit x y h

#print axioms ErdosWoods.four_explicit
#print axioms ErdosWoods.four_radical
```

Run `lake env lean Applications.lean` to check the
[corollaries](Applications.lean). These include the statement using
prime divisibility directly, the version indexed from 1 through 4, and
the proof that the minimum sufficient length is either 3 or 4.
Lengths up to 2 fail because $2,3$ and $8,9$ match.

Run `lake env lean Sharper.lean` for [stronger bounds at large heights](Sharper.lean).
Writing $R=\operatorname{rad}(y(y+1)(y+2)(y+3))$, the final interval gives
$\log R > 1.03973425\log y - 27.397653$ for all $y>0$ once combined
with the main theorem at small heights. In particular $y^{101}<R^{100}$
for $\log y\ge 922$ and $y^{27}<R^{26}$ for $\log y\ge 21527$.
The logarithms are natural. These additional results and the corollaries
above are separate from the five claims checked by the kernel replay.

Run `lake env lean Robust.lean` for [comparisons omitting primes](Robust.lean).
If a finite set $S$ of primes has $(\prod_{p\in S}p)^{1000}\le \max(x,y)$,
four positions still determine the start after ignoring all of $S$.
For matching triples at $0<x<y$, both neighbours $y-1$ and $y+3$ must
supply new primes absent from the gap $y-x$. The products of these
primes are coprime and their 1000th powers exceed $y-1$ and $y$,
respectively.

## Read the proof

The [reading guide](Proof.md) explains the six ratios, the local estimates,
the global comparison and the finite certificates.

* `src/FourTerms.lean` deduces the four-term statements from a spectral
  comparison. When $0<x<y$, matching prime divisors would force every
  prime in the block at $y$ to divide $y-x$. The radical would then
  divide $y-x<y$, contradicting the power inequality.
* `src/SpectralRows.lean` proves the spectral comparison for six rows.
  `src/SpectralCalibrated.lean` chooses the parameters and
  `src/SpectralCalibration.lean` combines the seven estimates for a
  common family of trials.
* `src/Grid/Comparison/ThousandReduction.lean` links the row bounds to
  the radical estimate. The arithmetic covers the initial interval,
  33 further bounded intervals, and one final unbounded interval.

This establishes the upper bound 4. The question whether three
positions suffice is separate. See [NOTICE.md](NOTICE.md) for attribution
and details of the included source excerpts.
