# A smaller upper bound for three consecutive prime supports

Let $x<y$ be positive integers. Suppose that for each $i=0,1,2$ every prime dividing $y+i$ also divides $x+i$. Put $N=y+1$, the larger middle term. The Lean proof gives

$$\ln N < \frac{9}{16}\,2^{219{,}299}.$$

In particular, a pair of distinct triples with identical prime supports must satisfy

$$N < \exp\!\left(\frac{9}{16}\,2^{219{,}299}\right) < 2^{2^{219{,}299}}.$$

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
The exponent $219{,}299$ is a refinement developed in this Lean project.
Both arguments use the work of Levent Alpöge, an anonymous collaborator and Claude.
Both prove the required instance of the length comparison.

The common argument factors $N^3-N$ into [three factors](Three/Blocks/Binary.lean) and represents the target using [a polynomial graph](Three/Bridge/GraphMap.lean) in length-two Witt coordinates.
[Interpolation](Three/Bridge/Interpolate.lean) gives an upper estimate and [a simultaneous witness](Three/Simultaneous/Witness.lean) gives a lower estimate.
[The rule](Three/Rule/Setup.lean) packages these estimates for comparison.
[The volume argument](Three/Volume/Paper.lean) and [the arithmetic construction](Three/Cutoff/Ready.lean) prove the comparison at the scales used in the [preprint](https://hexagonmath.org/pdf/2612.05329v1).

### How the exponent decreases

The two-scale proof on [the December 26 revision](https://github.com/troyjlee/erdos-woods/tree/073284a02eaf554c34bcde589c6c72d1895c120d/three/Three/Decoupled) and the [single-interval proof](https://github.com/troyjlee/erdos-woods/tree/45917368e1a895a370a2264501ca7beace646bc8/three) control different parts of the comparison. Here they work together. The single interval reduces the height needed to construct the levels. Separate scales for the ramp and the Gaussian coupling reduce the precision needed in the lattice comparison.

#### The arithmetic construction

The [height budget](Three/Window/Budget.lean) uses $J=(1000000/999994)\ln U$, where $U$ is the repeated divisor from the chosen row. In particular $J\ge(1772990/999994)\ln N$.

[Orthogonality](Three/Residue/NormalShift.lean) and the [projection formula](Three/Residue/FlatProject.lean) allow independent thinning of the summands. The [moment recurrence](Three/Residue/Moments.lean) and the [192nd moment estimate](Three/Residue/Accuracy.lean) let both projections use [the same number of samples](Three/Residue/Sampling.lean), $\lceil\lambda^3/t^4\rceil$. The [residue construction](Three/Residue/MaxLog.lean) needs one angular label.

The [interval](Three/Levels/Joint.lean) has frequency parameter $\lambda=(7071/10000)t^{41}$ and the level has scale $\Lambda=\lceil t^{40}\rceil$. This choice puts the two [variance parameters](Three/Levels/Accuracy.lean), after division by $\Lambda^2$, between $3749/10000$ and $3751/10000$. These are exactly the bounds required by [the two-scale frame](Three/Decoupled/Frame.lean). The [weighted lift](Three/Levels/Initial.lean) gives both the original row estimate and a tighter estimate for mass at most 16. In the latter case the extra height is at most $3217\Lambda^2J/t$.

#### Interpolation and the two error scales

The [grid](Three/Bridge/Grid.lean) has six directions of degrees $3,12,37,11,89,1$. The [interpolation proof](Three/Bridge/Interpolate.lean) divides the available order into ten shares. Four directions take two shares each. The final coordinate and the [reciprocal direction](Three/Bridge/Reciprocal.lean) take one apiece. For the four long directions, a nonzero [Sylvester determinant](Three/Bridge/SylvesterEstimate.lean) gives an edge bound of $(2d-1)(432275+1)^2$ at degree $d$. The remaining two directions use $864550$ and $1729099$ points.

The [auxiliary polynomial](Three/Orders/Scaled.lean) has order $10^6$ and degree at most $1704972$ in its second variable. Lean counts the coefficients by summing two arithmetic progressions symbolically. The [unit identity](Three/Blocks/BinaryUnit.lean) $S^{10}T+WV=1$ clears ten powers of the denominator per step. The [clearing argument](Three/Simultaneous/Clear.lean) then gives order $999999p$ at degree at most $228986778p$. The two Witt coordinates of the quotient $Y/S^{43}$ require denominator degrees $43$ and $44p$. Together with the weights in the [coefficient count](Three/Orders/Scaled.lean), this choice reduces the degree of the cleared witness and the number of samples in the fifth direction. The bounds for $p$ and $L$ in this calculation are $2^{60}$, covered by the existing threshold $2^{228}$.

The [balanced expressions](Three/Charts/Split.lean) share the outer boundary and account separately for the upper, lower and reduction errors. The [prime lift](Three/Decoupled/Lift.lean), [Gaussian coupling](Three/Decoupled/Coupling.lean) and [arithmetic queries](Three/Decoupled/Queries.lean) allow different parameters for the ramp and fine steps. The [numerical certificate](Three/Decoupled/Numbers.lean) uses

$$Q=(7893673\cdot 2^{77})^2,\qquad
\varepsilon_{\rm step}=\frac{211658461891763815977687155879141376}{2^{4532}},\qquad
t_{\min}=5033619\cdot 2^{2190}.$$

In the [symmetrization argument](Three/Decoupled/Geometric.lean), each doubling scales the initial error coefficient by $1/\sqrt{2}$. Summing the geometric series bounds the accumulated coefficient after $j$ steps by $(683/100)a(1-2^{-j/2})+4ja'$. Only the smaller term involving $a'$ grows linearly with the number of steps.

Reserving the final shift of depth one gives [twelve free coordinates](Three/Simplex/Zone.lean). The [volume estimate](Three/Window/Inputs.lean) uses $D=10987989$ and retains the additive contribution from rounding. The [degree comparison](Three/Volume/Movement.lean) uses $\Delta\ge 3000000$ to bound the rounding cost by $e/1000000$. Together these bounds cover the cost of the [comparison](Three/Window/Comparison.lean) with $e=1/180778$. The [single-scale calculation](Three/Window/Height.lean) also remains available at exponent $251732$.

The [fine Gaussian estimate](Three/Decoupled/Coupling.lean) uses Cauchy–Schwarz on the active coordinates. There are at most 16 of them, so the displacement bound uses a factor of 4 times the square root of the Gram form. In the coarse comparison the averaging interval scales with the standard deviation of each row. The [ramp estimate](Three/Decoupled/Lift.lean) counts the five coordinates that affect the first derivatives. The [graph comparison](Three/Window/Comparison.lean) checks that the available error is at least $(212058/1000000)e$ after rounding.

#### From the height to the exponent

The [scaled construction](Three/Arithmetic/Scaled.lean) needs $t^{99} B(J)\le J$, with

$$Z=2\ln J+4,\qquad B(J)=2\cdot 10^{47} Z^7.$$

[Row zero is exact](Three/Residue/Intervals.lean). The two other rows have different roles. The construction repeatedly uses row one, while it needs the initial approximation to row two only once. The [row tolerances](Three/Residue/IntervalScale.lean) are

$$\delta_1=\frac{1}{20 Z t^4},\qquad
\delta_2=\frac{24}{5t^4},\qquad
\delta_{\rm step}=\frac{1}{200 Z^2t^4}.$$

The [two upper towers](Three/Residue/First.lean) start at $\varepsilon=1/(40000t^{20})$ and share the same lower tower. The [transfer](Three/Residue/Intervals.lean) adds $\delta_1$ to the starting errors. The [singleton lift](Three/Levels/Lift.lean) uses the coefficient bound $(18/25)t^{b+1}$, so an error of $5/t^4$ still fits its angular budget.

Write $P=21Z$. The [entropy estimate](Three/Residue/Clip.lean) bounds the seed radius by $160P$. With mesh $8P/\varepsilon$, the [interpolation estimate](Three/Residue/Reserve.lean) requires an order of five times the squared mesh. Together with the [amplification estimate](Three/Residue/Amplification.lean) this gives the [cost factor](Three/Residue/Scale.lean) $10^{41}Z^7$.

The [terminal lift](Three/Residue/Terminal.lean) in row two costs at most $10^{47}Z^7\lambda^3 t^{14}$. The first row starts within $A=10^{47}Z^4\lambda^3t^{14}$. Each extension has a reserve of $4A$. The [height recurrence](Three/Residue/Intervals.lean) charges the extra $Z^3 A$ only once. This gives a total allowance of $(8 Z^2+Z^3)A\le 2 Z^3 A$ since $Z\ge 1000$. The setup still uses a separate bound involving $Z^{72}$.

Set $T=t_{\min}$ and $B_0=2\cdot10^{47}\cdot309000^7$. The [numerical certificate](Three/Decoupled/Criterion.lean) checks the single integer inequality

$$1000\cdot 5033619^{99}\cdot B_0 \le 997\cdot 2^{2489}.$$

If $\ln N\ge (9/16)\,2^{219299}$, then $J\ge(997/1000)\,2^{219299}$ by the height budget. Since $2489+2190\cdot 99=219299$, the certificate gives $T^{99}B_0\le J$. Take $t^{100}=(T/B_0)J$, so $t\ge T$. For all such $t$ the [growth estimate](Three/Arithmetic/Scaled.lean) gives

$$Z\le 309000+200\ln(t/T)\le 309000(t/T)^{1/72}.$$

It follows that $B(J)\le B_0(t/T)$ and hence $t^{99}B(J)\le J$. The radical inequality at this height rules out a match. Finally, $9/16<\ln 2$, so the [integer bound](Three/MeanScale/Main.lean) uses the same exponent $219299$.

## Specialization of Project 11

The [readable edition by Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups) helps locate the corresponding arguments. This build uses the original module names. It applies explicitly checked edits to thirty-eight modules in an isolated copy of the original Lean sources. The input checkout is untouched. The exact replacements and the individual input hashes are in `profile_sources.py`.

* `P.M44363` uses the factor height condition required by `P.M72925`. The [fixed](Three/Rule/Admissible.lean) and [variable](Three/Window/Budget.lean) height arguments both bound each factor’s logarithmic height by $J$.
* `P.M32193`, `P.M13860` and `P.M56624` separate the raw frequency cap $t\Lambda$ from the effective scale $\Lambda$. [The entropy estimate](Three/Levels/Entropy.lean) uses the square-root bound $1/(4t^7)$ to offset the extra factor of $t$.
* In `P.M11504` the two mesh approximations come from the same Gaussian construction. The Gram identities show that the difference itself is Gaussian. `P.M62188` and `P.M06879` preserve this relation when passing to the [two levels](Three/Levels/Assemble.lean). No independence assumption is needed.
* `P.M14276`, `P.M20073` and `P.M88351` keep the direct comparison available and add a comparison that uses this Gaussian error. With at most $22$ labels the weight is at most $44$. The [new bound](Three/Cutoff/Solution.lean) $792\cdot256D\le\Lambda/Q^{22}$ on the mesh error $D$ ensures a threshold margin $r=\Lambda/(18Q^{22})$ at least $256$ times the Gaussian error in $L^2$. Since $Q\le 2^{960}$, the Chernoff estimate $\exp(-256^2/2)$ bounds each tail by $1/(12Q^{22})$. The remaining error is bounded by $2\Lambda/(512Q^{33})$ in $L^2$. The two tail bounds, the second moment estimate and the Gaussian density bound together cost at most $(1/6+1/8+2/3)Q^{-22}<Q^{-22}$.
* The [test sizes](Three/Cutoff/GridSizes.lean) use spacing $J/Q^{11}$. The corresponding adjustments are in `P.M42109`, `P.M74046`, `P.M78515`, `P.M90801` and `P.M93290`. [The label count](Three/WeightsLift/Bounds.lean) bounds the number of columns by $25Q^{11}$ and the mass of large rows by $106Q^{22}$. Their [distance error](Three/Levels/Weights.lean) is at most $\Lambda/(512Q^{11})$. For mass at most $106$ the [initial row](Three/Levels/Initial.lean) has distance error $\Lambda/(512Q^{33})$ and height error $\Lambda^2 J/Q^{10}$. In particular $22+11=33$.
* The number of steps in `P.M78515` is at most $22(Q^{11}+1)\le 44 Q^{11}\le 512Q^{11}/9$. For the accumulated displacement, `P.M38777` uses $(512Q^{11}/9)(9\Lambda/(512Q^{11}))=\Lambda$. The remaining terms still fit the local estimate.
* The [quadratic estimate](Three/Residue/Quadratic.lean) uses $u=1/\sqrt t$ and bounds the largest quadratic contribution by $72u^2$ times the main term. This gives a [relative height loss](Three/Residue/HeightLaw.lean) of $100/t$ in place of $3/\sqrt t$. The [row calculation](Three/Levels/Weights.lean) uses $65536Q^{10}\le t$. The condition $637^3 Q^{33}\le t^3$ gives $637Q^{11}\le t$, enough for this estimate. [The displacement bound](Three/Cutoff/Solution.lean) follows from $1584\cdot256<637^2$. The coefficient in the [frame](Three/Levels/Frame.lean) is $2000$, so the logarithmic error is covered by $4000Q^{60}\le t^6\le J^{1/16}$. The [translation error](Three/Levels/NodeBounds.lean) needs only $200\cdot512^2 Q^{66}$ nodes.
* [The frame](Three/Levels/Frame.lean) allows rank $R=\lfloor\sqrt J\,t^6\rfloor$. The [rank estimate](Three/Levels/Powers.lean) uses $Q^{60}\le t^6$ and $t^{49}\le\sqrt J$. For the level coefficient $c$, [the validity proof](Three/Cutoff/Valid.lean) checks $c R\ln(2R)\le J/Q^{60}$ and $2cR^2\le J^2$. The first inequality controls the entropy and the second controls the height. `P.M14276`, `P.M93290`, `P.M96521`, `P.M38777`, `P.M86149` and `P.M19756` separate the two uses. The original quadratic condition remains available for `P.M20073`.
* `P.M44105`, `P.M54083` and `P.M04019` use this precision for positive translations, prime powers and negative translations. `P.M97351` records the bounds and the label count. [The construction](Three/Cutoff/Ideal.lean) supplies the required representatives. `P.M70656`, `P.M98575` and `P.M99090` use the small rows.
* `P.M17789`, `P.M38777`, `P.M21430`, `P.M61457` and `P.M79862` propagate the distance bounds through the prime selection argument. `P.M92248`, `P.M98938`, `P.M39455` and `P.M24522` pass the label count through the construction.
* For the separate single-scale calculation, write $B=2^{96}$ and $L=B\cdot9\cdot19(1+\lfloor\log_2 Q\rfloor)$. For $Q\ge 2^{228}$, Lean proves $38L^2\le Q$. The norm estimate in `P.M60317` and `P.M38777` uses $n\le 2$ and at most $22$ labels to bound the Lipschitz constant by $Q^6\Lambda J/L$. The smaller summand is bounded by an eighth of the larger one in the estimate of the norm. After absorbing the logarithmic loss, `P.M19756` keeps a factor $1/B$. The [row estimates](Three/MeanScale/MatrixError.lean) track errors $\Lambda/(B^2Q^i)$ for $i=9,10$. This lets the [averaging argument](Three/MeanScale/Mean.lean) use a width smaller by a factor of $B$. The proofs in `P.M72146`, `P.M86149`, `P.M11911` and `P.M40186` use local error $Q^{-22}$, and [the fractional estimate](Three/MeanScale/Evaluation.lean) gives radius $2/(Q^{10}\sqrt{Q})$ for a row of weight at most $Q$.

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

After building the lower bound as well, the [combined verification](../README.md#three-consecutive-integers) checks the two interval theorems with the same verifier.
