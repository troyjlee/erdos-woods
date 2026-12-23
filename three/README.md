# A smaller upper bound for three consecutive prime supports

Let $x<y$ be positive integers. Suppose that for each $i=0,1,2$ every prime dividing $y+i$ also divides $x+i$. Put $N=y+1$, the larger middle term. The Lean proof gives

$$\ln N < 2^{966{,}420}.$$

In particular, a pair of distinct triples with identical prime supports must satisfy

$$N < \exp(2^{966{,}420}) < 2^{2^{966{,}421}}.$$

The remaining range is finite and far too large for enumeration. Whether any counterexample exists remains open in this work.

## Results

[Main.lean](Three/MeanScale/Main.lean) contains six theorems in `ErdosWoods.Three.MeanScale`. Their full statements appear in the Mathlib-only [Reference.lean](Three/MeanScale/Reference.lean).

| Theorem | Conclusion |
| --- | --- |
| `radical` | For $N\ge 2$ above the logarithmic threshold, $\operatorname{rad}(N^3-N)^{2500}>N^{2501}$ |
| `inclusion` | Upper bound for $\ln(y+1)$ under one-sided support inclusion |
| `counterexample` | Bounds for $\ln(y+1)$ and $y+1$ under equality |
| `centres` | One-sided logarithmic bound stated using centres $2\le M<N$ |
| `natural` | A bound in natural numbers using two powers of two |
| `finite` | Finiteness of the set of ordered pairs of starts with one-sided inclusion |

The Lean statements about starts also allow zero, using Mathlib's convention that `Nat.primeFactors 0` is empty. The implication from the radical inequality follows because each prime dividing $N^3-N$ divides $y-x$. Their product is therefore less than $N$.

## The published bound and the refinement

Theorem 1 and Corollary 2 of [justin’s preprint](https://hexagonmath.org/2612.05329v1) (December 21, 2026) give the exponent $31{,}403{,}743$.
The [original cutoff](Three/Cutoff/Main.lean) and [its independent statements](Three/Cutoff/Reference.lean) are included here.
The exponent $966{,}420$ is a refinement developed in this Lean project.
Both arguments use the work of Levent Alpöge, an anonymous collaborator and Claude.
Both prove the required instance of the length comparison.

The common argument factors $N^3-N$ into [five blocks](Three/Blocks/Compact.lean) and represents the target using [a polynomial graph](Three/Bridge/GraphMap.lean) in length-two Witt coordinates.
[Interpolation](Three/Bridge/Interpolate.lean) gives an upper estimate and [a simultaneous witness](Three/Simultaneous/Witness.lean) gives a lower estimate.
[The rule](Three/Rule/Setup.lean) packages these estimates for comparison.
[The volume argument](Three/Volume/Paper.lean) and [the arithmetic construction](Three/Cutoff/Ready.lean) prove the comparison at the scales used in the [preprint](https://hexagonmath.org/pdf/2612.05329v1).

### How the exponent decreases

1. [Orthogonality under invariant translations](Three/Residue/NormalShift.lean) gives an [exact projection formula](Three/Residue/FlatProject.lean) when one component is semistable. This lets [the thinning operator](Three/Residue/FlatThin.lean) act separately on independent summands. A [recurrence for the even moments](Three/Residue/Moments.lean) gives a twenty-fourth moment bound. Both projections can use [the same sample count](Three/Residue/Sampling.lean) of $\lceil \lambda^3\rceil$. The [first sampling step](Three/Residue/First.lean) uses a [logarithmic cutoff](Three/Residue/IntervalScale.lean) of $10^7(2\ln J+4)$ for the Gaussian frequencies. A [joint exponential potential](Three/Residue/Potential.lean) handles rounding across primes and the degree. For $\lambda=\lceil t^{51}\rceil$, the [return projection](Three/Residue/Recover.lean) uses width $32t$, so the final rounded additions cost less than those for the intermediate projections. This gives an [interpolation estimate](Three/Residue/MaxLog.lean) with exponent $201$. In the [simultaneous lift](Three/Levels/Assemble.lean) the loss carries a single factor of $\lambda$ and the available height carries $\lambda^2$. The [two levels](Three/Levels/Frame.lean) have ranks $\lfloor t^{60}\rfloor$ and $\lfloor t^{67}\rfloor$. The [larger frame](Three/Levels/Powers.lean) can use rank up to $\lfloor J^{19/40}\rfloor$ and height $J^{34/20}$. These estimates give a [construction](Three/Levels/Construction.lean) with $J=t^{155}$ in place of $J=t^{1141}$.
2. [The length comparison](Three/Balance/ComparisonLaw.lean) and [error estimate](Three/Balance/Separate.lean) separate the numerical error from the minimum allowed scale. For $e=1/6380000$ the arithmetic comparison can use an allowance of $5e$.
3. [Averaging](Three/MeanScale/Average.lean) over an interval of width $\Lambda/(Q^4\sqrt Q)$ gives [a normalized error bound](Three/MeanScale/NFrames.lean) of $230/(Q^4\sqrt Q)$. [The residual](Three/Volume/Residual.lean) vanishes almost surely at depth zero. At depth one [a Gaussian tail estimate](Three/Refine/Gaussian.lean) gives a [volume factor](Three/Refine/NormalChosen.lean) below $2^{1174}$.
4. A [weighted table of nineteen rows](Three/Blocks/CompactParts.lean) groups the factors of the cubic into five blocks. The table guarantees $\ln U\ge 1.75593\ln N$ in the range used here. [The polynomial parametrization](Three/Bridge/Fibres.lean) enforces both graph equations identically. For $i>0$ write $X_i=1+S^6 h_i$ and set $B=\prod_{i>0}X_i^{w_i}$. Then $Y=B h_0$ and $X_0=h_0(Y^2-S^{110})$. Writing $V=1+S^6 k$ also makes $T=(1-WV)/S^6$ a polynomial. Since the auxiliary prime avoids $N^3-N$, [the target lifts](Three/Bridge/Lift.lean) modulo $p^2$. [The grid](Three/Bridge/Grid.lean) has seven variables with degree bounds $3,6,8,12,30,360,1$. [Interpolation](Three/Bridge/Interpolate.lean) uses two thirteenths of the vanishing order for each of the first six variables and one thirteenth for the last, which requires only one Witt digit. [Weighting the second coordinate](Three/Orders/Scaled.lean) by $\lceil 56p/55\rceil$ matches the ratio of the two denominator degrees. [Clearing denominators](Three/Simultaneous/Homogeneous.lean) costs at most $480673p$. This gives [a degree bound](Three/Simultaneous/GraphTerms.lean) of $1481225p$ at order $4999p$. [The threshold](Three/Threshold/Numbers.lean) leaves $32e$ for interpolation. The first six variables use a quota of $1295939$ times the axis degree, and the last uses $2591877$. The resulting [expression count](Three/Rule/Leaves.lean) is below $2^{345}$. The [ten axes](Three/Ambient/Axes.lean) use [seventeen Witt coordinates](Three/Volume/Coordinates.lean). The five block variables, $S$ and $Y$ each take two digits, and $T,V,W$ each take one.
5. [The final calculation](Three/MeanScale/MFibres.lean) takes $Q=10{,}655{,}484{,}747{,}076\cdot 2^{302}$. It uses $2^{60} Q^{54}\le t^3$ and $J=7\ln N$. Lean checks the integer power comparison

$$(2^{60}\cdot 10{,}655{,}484{,}747{,}076^{54})^{155}\le 2^{371{,}526}.$$

Since $371{,}526+302\cdot 54\cdot 155=3\cdot 966{,}422$, it suffices to have $J\ge 2^{966{,}422}$. The factor $7>4$ gives the stated exponent $966{,}420$ for $\ln N$. The radical inequality then rules out a match.

## Specialization of Project 11

The [readable edition by Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups) helps locate the corresponding arguments. This build uses the original module names. It applies explicitly checked edits to twenty-five modules in an isolated copy of the original Lean sources. The input checkout is untouched. The exact replacements and the individual input hashes are in `profile_sources.py`.

* The comparison in `P.M14276`, `P.M20073` and `P.M88351` uses a band of radius $\Lambda/(6Q^{24})$. A bound of $22$ labels gives total weight at most $44$ and displacement at most $\Lambda/(15 Q^{36})$. The concentration and density terms cost at most $1/(3Q^{24})$ and $2/(3Q^{24})$, respectively.
* [The initial row](Three/Levels/Initial.lean) has two bounds. For mass up to $106Q^{26}$ the [distance error](Three/Levels/Weights.lean) is at most $\Lambda/Q^{28}$. For mass at most $106$ the error is at most $\Lambda/Q^{54}$, with height error $\Lambda^2 J/Q^9$. [The label count](Three/WeightsLift/Bounds.lean) also bounds the number of columns by $Q^{14}/4$. The initial lift and the row estimates share the requirement $2^{60} Q^{54}\le t^3$. Its cube root gives $2^{20}Q^{18}\le t$ and hence $1024Q^9\le\sqrt{t}$.
* `P.M44105`, `P.M54083` and `P.M04019` use this precision for positive translations, prime powers and negative translations. `P.M97351` records the bounds and the label count. [The construction](Three/Cutoff/Ideal.lean) supplies the required representatives. `P.M70656`, `P.M98575` and `P.M99090` use the small rows.
* `P.M17789`, `P.M38777`, `P.M21430`, `P.M61457` and `P.M79862` propagate the distance bounds through the prime selection argument. `P.M92248`, `P.M98938`, `P.M39455` and `P.M24522` pass the label count through the construction.
* Write $L=16\cdot19(1+\lfloor\log_2 Q\rfloor)$. For $Q\ge 2^{40}$, Lean proves $64L^2\le Q$. The norm estimate in `P.M60317` and `P.M38777` uses $n\le 2$ and at most $22$ labels to bound the Lipschitz constant by $Q^7\Lambda J/L$. This absorbs the logarithmic loss in `P.M19756`. The proofs in `P.M72146`, `P.M86149`, `P.M11911` and `P.M40186` use local error $Q^{-24}$, and [the fractional estimate](Three/MeanScale/Evaluation.lean) gives radius $2/(Q^{11}\sqrt{Q})$ for a row of weight at most $Q$.

Lean rebuilds the downstream proofs. The target statements use only Mathlib definitions and are checked separately.

## Rebuild and verify

The project includes the 2,359 modules it uses from Project 11.
[The original release](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/original)
and its [notice](vendor/project-11/NOTICE) credit Levent Alpöge, an anonymous collaborator and Claude.
The [preparation script](prepare.py) checks the imported sources against their pinned digest,
applies [the twenty-five module edits](profile_sources.py) in a separate build directory, and checks a second digest.
An optional argument to `prepare.py` can point to another copy of the original `Arithmetic/project-11` directory.

Use Lean v4.34.1 through Elan and Python 3.11 or later. From the repository root run

~~~sh
cd three
shasum -a 256 -c SHA256SUMS
python3 -I prepare.py
lake exe cache get
LEAN_NUM_THREADS=3 lake build
lake env lean -j2 -s65536 --run Three/Cutoff/Verify.lean
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean
~~~

The build checks [the six original statements](Three/Cutoff/Tests.lean) and [the six refined statements](Three/MeanScale/Tests.lean). Each verifier, [original](Three/Cutoff/Verify.lean) or [refined](Three/MeanScale/Verify.lean), loads the statements and proof separately, compares shared declarations, rejects unsafe or partial dependencies, and checks the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. It replays the transitive dependencies from an empty kernel, then asks that kernel to accept each theorem at its independent type. The final six lines report the individual checks. Both the source build and kernel replay can take substantial time.
