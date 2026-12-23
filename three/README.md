# An explicit upper bound for three consecutive prime supports

Let $x<y$ be positive integers. Suppose that for each $i=0,1,2$ every prime dividing $y+i$ also divides $x+i$. Put $N=y+1$, the larger middle term. The Lean proof gives

$$\ln N < 2^{31{,}403{,}743}.$$

In particular, a pair of distinct triples with identical prime supports must satisfy

$$N < \exp(2^{31{,}403{,}743}) < 2^{2^{31{,}403{,}744}}.$$

The remaining range is finite and far too large for enumeration. Whether any counterexample exists remains open in this work.

## Results

[Main.lean](Three/Cutoff/Main.lean) contains six theorems in `ErdosWoods.Three.Cutoff`. Their full statements appear in the Mathlib-only [Reference.lean](Three/Cutoff/Reference.lean).

| Theorem | Conclusion |
| --- | --- |
| `radical` | For $N\ge 2$ above the logarithmic threshold, $\operatorname{rad}(N^3-N)^{2500}>N^{2501}$ |
| `inclusion` | Upper bound for $\ln(y+1)$ under one-sided support inclusion |
| `counterexample` | Bounds for $\ln(y+1)$ and $y+1$ under equality |
| `centres` | One-sided logarithmic bound stated using centres $2\le M<N$ |
| `natural` | A bound in natural numbers using two powers of two |
| `finite` | Finiteness of the set of ordered pairs of starts with one-sided inclusion |

The Lean statements about starts also allow zero, using Mathlib's convention that `Nat.primeFactors 0` is empty. The implication from the radical inequality follows because each prime dividing $N^3-N$ divides $y-x$. Their product is therefore less than $N$.

## Where the constant comes from

This is a Lean proof of Theorem 1 and Corollary 2 of [justin, *An explicit height threshold for the three-term Erdős–Woods problem*](https://hexagonmath.org/2612.05329v1), Hexagon 2612.05329v1 (21 December 2026). It follows the [preprint](https://hexagonmath.org/pdf/2612.05329v1), using the method of Levent Alpöge, an anonymous collaborator and Claude and the length-two Witt coordinates discussed there. The six results above include a proof of the required instance of the fixed-parameter comparison.

1. [Blocks](Three/Blocks/Parts.lean) supplies six integral factors. [GraphMap](Three/Bridge/GraphMap.lean) constructs the integral graph of degree at most 111, and [Lift](Three/Bridge/Lift.lean) matches it to the rational target.
2. [The count](Three/Orders/Many.lean) and [the cubic expansion](Three/Orders/Roots.lean) give the two-variable polynomial. [The simultaneous count](Three/Simultaneous/Witness.lean) constructs a nonvanishing witness with three order conditions.
3. [Interpolation](Three/Bridge/Interpolate.lean) propagates vanishing from the finite grid. [The rule](Three/Rule/Setup.lean) distinguishes the origin, the grid points and the target. [Length](Three/Rule/Length.lean) connects the upper and lower tests to the two Project 11 length conditions.
4. [The charts](Three/Charts/Back.lean) and [the volume calculation](Three/Volume/Paper.lean) reduce the comparison to simultaneous approximation of a finite family of queries. The model has 13 coordinates and 22 columns. The two scales are $2^{600}$ and $Q=2^{960}$.
5. [The residue estimates](Three/Residue/MaxLog.lean), [the two levels](Three/Levels/Construction.lean) and [the frame](Three/Cutoff/Solution.lean) supply the arithmetic input. [Numbers](Three/Arithmetic/Numbers.lean) uses $t^{1141}=J$ and $512Q^{86}\le t^3$. This last inequality follows from $3\cdot31{,}403{,}743=1141(9+86\cdot960)$.
6. [The prime choice](Three/WeightsLift/Prime.lean), [the lattice representation](Three/Cutoff/Choose.lean) and [the slope bounds](Three/Slopes/Estimates.lean) give the required approximation error. [Ready](Three/Cutoff/Ready.lean) proves the arithmetic comparison and [Apply](Three/Rule/Apply.lean) gives the radical inequality.

## Specialization of Project 11

The [readable edition by Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups) helps locate the corresponding arguments. This build uses the original module names. It applies explicitly checked edits to five modules in an isolated copy of the original Lean sources. The input checkout is untouched. The exact replacements and the individual input hashes are in `profile_sources.py`.

* In `P.M14276`, the comparison of the two local models allows $\Lambda/Q^{54}$ in place of $\Lambda/Q^{60}$. The numerical proof in `P.M20073` and the use of the comparison in `P.M88351` are adjusted accordingly.
* In `P.M97351`, the height estimate in the representation allows $\Lambda J/Q^9$. The distance estimate retains the exponent 60. In `P.M70656`, the original height estimate implies the revised one. [Ideal](Three/Cutoff/Ideal.lean) proves the estimate for the weights used here.

Lean rebuilds the downstream proofs. The six target statements use only Mathlib definitions and are checked separately.

## Rebuild and verify

The project includes the 2,489 modules it uses from Project 11.
[The original release](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/original)
and its [notice](vendor/project-11/NOTICE) credit Levent Alpöge, an anonymous collaborator and Claude.
The [preparation script](prepare.py) checks the imported sources against their pinned digest,
applies [the five module edits](profile_sources.py) in a separate build directory, and checks a second digest.
An optional argument to `prepare.py` can point to another copy of the original `Arithmetic/project-11` directory.

Use Lean v4.34.1 through Elan and Python 3.11 or later. From the repository root run

~~~sh
cd three
shasum -a 256 -c SHA256SUMS
python3 -I prepare.py
lake exe cache get
LEAN_NUM_THREADS=3 lake build
lake env lean -j2 -s65536 --run Three/Cutoff/Verify.lean
~~~

The build checks all six examples in [Tests.lean](Three/Cutoff/Tests.lean). [Verify.lean](Three/Cutoff/Verify.lean) loads the statements and proof separately, compares shared declarations, rejects unsafe or partial dependencies, and checks the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. It replays the transitive dependencies from an empty kernel, then asks that kernel to accept each theorem at its independent type. The final six lines report the individual checks. Both the source build and kernel replay can take substantial time.
