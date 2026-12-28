# A smaller upper bound for three consecutive prime supports

Let $x<y$ be positive integers. Suppose that for each $i=0,1,2$ every prime dividing $y+i$ also divides $x+i$. Put $N=y+1$, the larger middle term. The Lean proof gives

$$\ln N < 2^{252{,}398}.$$

In particular, a pair of distinct triples with identical prime supports must satisfy

$$N < \exp(2^{252{,}398}) < 2^{2^{252{,}399}}.$$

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
The exponent $252{,}398$ is a refinement developed in this Lean project.
Both arguments use the work of Levent Alpöge, an anonymous collaborator and Claude.
Both prove the required instance of the length comparison.

The common argument factors $N^3-N$ into [three factors](Three/Blocks/Binary.lean) and represents the target using [a polynomial graph](Three/Bridge/GraphMap.lean) in length-two Witt coordinates.
[Interpolation](Three/Bridge/Interpolate.lean) gives an upper estimate and [a simultaneous witness](Three/Simultaneous/Witness.lean) gives a lower estimate.
[The rule](Three/Rule/Setup.lean) packages these estimates for comparison.
[The volume argument](Three/Volume/Paper.lean) and [the arithmetic construction](Three/Cutoff/Ready.lean) prove the comparison at the scales used in the [preprint](https://hexagonmath.org/pdf/2612.05329v1).

### How the exponent decreases

1. [Orthogonality under invariant translations](Three/Residue/NormalShift.lean) gives an [exact projection formula](Three/Residue/FlatProject.lean) when one component is semistable. This lets [the thinning operator](Three/Residue/FlatThin.lean) act separately on independent summands. A [recurrence for the even moments](Three/Residue/Moments.lean) gives a bound for the 192nd moment. Both projections can use [the same sample count](Three/Residue/Sampling.lean) of $\lceil \lambda^3/t^4\rceil$. The [first sampling step](Three/Residue/First.lean) uses a [logarithmic cutoff](Three/Residue/IntervalScale.lean) of $10^7(2\ln J+4)$ for the Gaussian frequencies. A [joint exponential potential](Three/Residue/Potential.lean) handles rounding across primes and the degree. The [residue construction](Three/Residue/MaxLog.lean) needs just one angular label. It uses $\lambda=7t^{41}/10$, [width $32t$ on return](Three/Residue/Recover.lean), and a grid of $\lceil t^5\rceil+2$ points. Its distance and exceptional fraction are both of order $t^{-4}$, with additive height cost $t^{138}/4$. The [single interval](Three/Levels/Joint.lean) runs from $\lambda(1-1/(4t^2))$ to $\lambda(1+1/(2t^2))$. The [variance](Three/Levels/Accuracy.lean) lies between $\Lambda^2/3$ and $2\Lambda^2/5$ for $\Lambda=\lceil t^{40}\rceil$. [One rounding](Three/Levels/Lift.lean) costs at most $2+2t^{41}/t^4$ in distance. For [the height](Three/Levels/Assemble.lean) we need $t^2t^{138}\le t^{40}J$. [Clipping the weighted sum](Three/Levels/Clipped.lean) uses the 220th Gaussian moment to keep the distance error at most one. The [two levels](Three/Levels/Frame.lean) have ranks $\lfloor t^{43}\rfloor$ and $\lfloor t^{49}\rfloor$. The [larger frame](Three/Levels/Powers.lean) can use rank up to $\lfloor \sqrt J\,t^6\rfloor$ and height $J^{30/16}$. [Keeping the coefficient](Three/Levels/Weights.lean) of $t^2$ in the height bound allows [the final power comparison](Three/Levels/Powers.lean) to use $1000\Lambda^2t^2\le J^{14/16}$. These estimates give a [construction](Three/Levels/Construction.lean) with $J=t^{100}$ in place of $J=t^{1141}$.
2. The [height budget](Three/Window/Budget.lean) uses $J=(100000/99999)\ln U$, where $U$ is the repeated divisor from the chosen row. This keeps the main weight at $99999/100000$ and allows the [coefficient of $Y$](Three/Window/Units.lean) to be $55\cdot394811/38500000$. [The comparison](Three/Window/Comparison.lean) uses $e=1/205700$. [The degree bound](Three/Window/Numbers.lean) retains $24e/25$ from rounding. [The transfer](Three/Window/Transfer.lean) only needs [the normalized error](Three/Window/Cost.lean) to be at most $(1-e)e/5$.
3. [Averaging](Three/MeanScale/Average.lean) over an interval of width $\Lambda/(2^{96}Q^4\sqrt Q)$ gives [a normalized error bound](Three/MeanScale/NFrames.lean) of $230/(2^{96}Q^4\sqrt Q)$. [The residual](Three/Volume/Residual.lean) vanishes almost surely at depth zero. At depth one [the new region](Three/Simplex/Zone.lean) bounds the sum of sixteen vertical displacements. At each of the eleven first digits, a [triangle](Three/Simplex/Triangle.lean) permits negative displacement. [Summing the disjoint regions](Three/Simplex/Pieces.lean) contributes a factor of $\sum_{k=0}^{11}\binom{11}{k}2^{-k}16^{16-k}/(16-k)!$. The [Gaussian estimate](Three/Simplex/Factor.lean) retains a factor of $(1273/1000)^{16}$. The [five possible tail losses](Three/Simplex/Tilt.lean) are bounded at a common shift $a=124109/100000$. The [final parameters](Three/Window/Scale.lean) use a physical width of $1/23040000$ and an effective denominator of $12636000$ in the volume estimate.
4. A [weighted table of seven rows](Three/Blocks/BinaryParts.lean) uses nonempty subset sums of $(1,b,c)$ to group the cubic as $X_0X_1^b X_2^c$. Each row picks $(b,c)$ from $(2,4),(2,7),(2,8),(2,14),(2,15),(4,15),(4,18)$. For exponents below $2900$ the kernel checks the weighted cost directly. For larger exponents it removes copies of the largest sum until the remainder is at least twice that sum and less than three times it. This gives a weighted cost of at most $1+(113319/1000000)(e-1)$ for a positive exponent $e$. One row gives $\ln U\ge 1.77299\ln N$. The [polynomial parametrization](Three/Bridge/Fibres.lean) uses $S=1+u_4$, $\psi=1+S u_3$, $X_1=\psi(1+Su_1)$ and $X_2=1+Su_2$. Setting $Y=u_0X_1^bX_2^c$ and $X_0=u_0(Y^2-S^{110})$ enforces the main equation. Separate cofactors $Z_i=\psi\prod_{j\ne i}X_j$ share the same $\psi$. Let $P_5$ consist of the terms through degree five in the formal series for $1/W$ in $S$. Taking $V=P_5+S^6u_5$ gives a polynomial $T$ with $S^6T+WV=1$. The auxiliary prime avoids $N^3-N$, so [the target lifts](Three/Bridge/Lift.lean) modulo $p^2$. [The grid](Three/Bridge/Grid.lean) has six variables with degree bounds $3,9,37,10,113,1$. [Interpolation in five variables](Three/Bridge/Interpolate.lean) reserves two elevenths of the vanishing order for $u_3$. For this last step, [adjusting $u_1$](Three/Bridge/Adjust.lean) keeps $X_1$ fixed modulo $p^2$. The long Witt coordinates stay fixed, while each short coordinate has the form $A/\psi+B+C\psi$. [Clearing the denominator](Three/Bridge/LowCurve.lean) then allows ordinary interpolation with multiplicities at [the nonzero samples](Three/Bridge/Regular.lean). [Weighting the second coordinate](Three/Orders/Scaled.lean) by $\lceil 56p/55\rceil$ keeps [the denominator cost](Three/Simultaneous/Homogeneous.lean) at most $480673p$. This gives [a degree bound](Three/Simultaneous/GraphTerms.lean) of $1481225p$ at order $4999p$. [The upper tests](Three/Window/Upper.lean) change the length by a factor of $100002/100000$ to reuse the interpolation theorem. The [lower test](Three/Window/Lower.lean) uses the recovered degree bound. [Interpolation on a line](Three/Bridge/Tight.lean) allocates different orders to the two elimination steps. For $d=3,9,37,113$, [substitution in Witt coordinates](Three/Bridge/Vertical.lean) sends a polynomial of weighted degree $N$ to vertical degree at most $N$. [Two polynomials in the derivative ideal](Three/Bridge/SylvesterPair.lean) give a nonzero [Sylvester determinant](Three/Bridge/SylvesterEstimate.lean). [Counting the offsets in its rows](Three/Bridge/SylvesterCounts.lean) bounds the degree and the order of vanishing of the determinant. This gives an [edge bound](Three/Bridge/Anisotropic.lean) of $(2d-1)(M+1)^2$ at $M=498502$. The variable $u_5$ uses $997004$. In the [reciprocal direction](Three/Bridge/Reciprocal.lean), at least $997004$ of the $997005$ samples are regular. The [expression count](Three/Rule/Leaves.lean) is below $2^{228}$. The [eleven axes](Three/Ambient/Axes.lean) use [sixteen Witt coordinates](Three/Volume/Coordinates.lean). The three factors, $S$ and $Y$ each take two digits. The cofactors and $T,V,W$ each take one.
5. [The final calculation](Three/Window/Height.lean) takes $Q=1{,}602{,}148{,}377{,}600\cdot 2^{188}$. It uses $2^{30} Q^{33}\le t^3$ and $J\ge(177299/99999)\ln N$. Lean checks the integer power comparison

$$(2^{30}\cdot 1{,}602{,}148{,}377{,}600^{33})^{100}\le 2^{136{,}794}.$$

Since $136{,}794+188\cdot 33\cdot 100=3\cdot 252{,}398$, it suffices to have $J\ge 2^{252{,}398}$. This follows whenever $\ln N\ge 2^{252{,}398}$. The radical inequality then rules out a match.

## Specialization of Project 11

The [readable edition by Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups) helps locate the corresponding arguments. This build uses the original module names. It applies explicitly checked edits to thirty-eight modules in an isolated copy of the original Lean sources. The input checkout is untouched. The exact replacements and the individual input hashes are in `profile_sources.py`.

* `P.M44363` uses the factor height condition required by `P.M72925`. The [fixed](Three/Rule/Admissible.lean) and [variable](Three/Window/Budget.lean) height arguments both bound each factor’s logarithmic height by $J$.
* `P.M32193`, `P.M13860` and `P.M56624` separate the raw frequency cap $t\Lambda$ from the effective scale $\Lambda$. [The entropy estimate](Three/Levels/Entropy.lean) uses the square-root bound $1/(4t^7)$ to offset the extra factor of $t$.
* In `P.M11504` the two mesh approximations come from the same Gaussian construction. The Gram identities show that the difference itself is Gaussian. `P.M62188` and `P.M06879` preserve this relation when passing to the [two levels](Three/Levels/Assemble.lean). No independence assumption is needed.
* `P.M14276`, `P.M20073` and `P.M88351` keep the direct comparison available and add a comparison that uses this Gaussian error. With at most $22$ labels the weight is at most $44$. The [new bound](Three/Cutoff/Solution.lean) $792\cdot256D\le\Lambda/Q^{22}$ on the mesh error $D$ ensures a threshold margin $r=\Lambda/(18Q^{22})$ at least $256$ times the Gaussian error in $L^2$. Since $Q\le 2^{960}$, the Chernoff estimate $\exp(-256^2/2)$ bounds each tail by $1/(12Q^{22})$. The remaining error is bounded by $2\Lambda/(512Q^{33})$ in $L^2$. The two tail bounds, the second moment estimate and the Gaussian density bound together cost at most $(1/6+1/8+2/3)Q^{-22}<Q^{-22}$.
* The [test sizes](Three/Cutoff/GridSizes.lean) use spacing $J/Q^{11}$. The corresponding adjustments are in `P.M42109`, `P.M74046`, `P.M78515`, `P.M90801` and `P.M93290`. [The label count](Three/WeightsLift/Bounds.lean) bounds the number of columns by $25Q^{11}$ and the mass of large rows by $106Q^{22}$. Their [distance error](Three/Levels/Weights.lean) is at most $\Lambda/(512Q^{11})$. For mass at most $106$ the [initial row](Three/Levels/Initial.lean) has distance error $\Lambda/(512Q^{33})$ and height error $\Lambda^2 J/Q^{10}$. In particular $22+11=33$.
* The number of steps in `P.M78515` is at most $22(Q^{11}+1)\le 44 Q^{11}\le 512Q^{11}/9$. For the accumulated displacement, `P.M38777` uses $(512Q^{11}/9)(9\Lambda/(512Q^{11}))=\Lambda$. The remaining terms still fit the local estimate.
* The [quadratic estimate](Three/Residue/Quadratic.lean) uses $u=1/\sqrt t$ and bounds the largest quadratic contribution by $72u^2$ times the main term. This gives a [relative height loss](Three/Residue/HeightLaw.lean) of $100/t$ in place of $3/\sqrt t$. The [row calculation](Three/Levels/Weights.lean) uses $65536Q^{10}\le t$. The condition $2^{30} Q^{33}\le t^3$ gives $1024Q^{11}\le t$, enough for this estimate. [The displacement bound](Three/Cutoff/Solution.lean) follows from $1584\cdot256<1024^2$. The coefficient in the [frame](Three/Levels/Frame.lean) is $2000$, so the logarithmic error is covered by $4000Q^{60}\le t^6\le J^{1/16}$. The [translation error](Three/Levels/NodeBounds.lean) needs only $200\cdot512^2 Q^{66}$ nodes.
* [The frame](Three/Levels/Frame.lean) allows rank $R=\lfloor\sqrt J\,t^6\rfloor$. The [rank estimate](Three/Levels/Powers.lean) uses $Q^{60}\le t^6$ and $t^{49}\le\sqrt J$. For the level coefficient $c$, [the validity proof](Three/Cutoff/Valid.lean) checks $c R\ln(2R)\le J/Q^{60}$ and $2cR^2\le J^2$. The first inequality controls the entropy and the second controls the height. `P.M14276`, `P.M93290`, `P.M96521`, `P.M38777`, `P.M86149` and `P.M19756` separate the two uses. The original quadratic condition remains available for `P.M20073`.
* `P.M44105`, `P.M54083` and `P.M04019` use this precision for positive translations, prime powers and negative translations. `P.M97351` records the bounds and the label count. [The construction](Three/Cutoff/Ideal.lean) supplies the required representatives. `P.M70656`, `P.M98575` and `P.M99090` use the small rows.
* `P.M17789`, `P.M38777`, `P.M21430`, `P.M61457` and `P.M79862` propagate the distance bounds through the prime selection argument. `P.M92248`, `P.M98938`, `P.M39455` and `P.M24522` pass the label count through the construction.
* Write $B=2^{96}$ and $L=B\cdot9\cdot19(1+\lfloor\log_2 Q\rfloor)$. For $Q\ge 2^{228}$, Lean proves $38L^2\le Q$. The norm estimate in `P.M60317` and `P.M38777` uses $n\le 2$ and at most $22$ labels to bound the Lipschitz constant by $Q^6\Lambda J/L$. The smaller summand is bounded by an eighth of the larger one in the estimate of the norm. After absorbing the logarithmic loss, `P.M19756` keeps a factor $1/B$. The [row estimates](Three/MeanScale/MatrixError.lean) track errors $\Lambda/(B^2Q^i)$ for $i=9,10$. This lets the [averaging argument](Three/MeanScale/Mean.lean) use a width smaller by a factor of $B$. The proofs in `P.M72146`, `P.M86149`, `P.M11911` and `P.M40186` use local error $Q^{-22}$, and [the fractional estimate](Three/MeanScale/Evaluation.lean) gives radius $2/(Q^{10}\sqrt{Q})$ for a row of weight at most $Q$.

Lean rebuilds the downstream proofs. The target statements use only Mathlib definitions and are checked separately.

## Rebuild and verify

The project includes the 2,359 modules it uses from Project 11.
[The original release](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/original)
and its [notice](vendor/project-11/NOTICE) credit Levent Alpöge, an anonymous collaborator and Claude.
The [preparation script](prepare.py) checks the imported sources against their pinned digest,
applies [the thirty-eight module edits](profile_sources.py) in a separate build directory, and checks a second digest.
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
