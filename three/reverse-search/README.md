# Checking reverse exponent 43

For matching triples with forward powers $(2,3,7)$ in any order, [Lean excludes the common reverse exponent 43](../Three/BeneluxScanExclusion.lean). In particular, at some position $s$ a prime $p$ has $v_p(x+s)>43v_p(y+s)>0$.

The theorem `Search43.boxes` in [BeneluxScanBounds.lean](../Three/BeneluxScanBounds.lean) supplies the necessary conditions used by both Python searches. Lean verifies the [row generation](../Three/BeneluxScanRows.lean), [interval filters](../Three/BeneluxScanSound.lean) and [all 37 interval checks](../Three/BeneluxScanChecked.lean) independently. The Python counts below describe the larger search before applying the interval filters.

## Reproduce the calculation

From the `three/` directory, with the repository's Lean toolchain, Mathlib dependencies and Python 3.9 or newer available, run

```sh
lake build Three.BeneluxScanExclusion Three.MeanScale.Reference
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-43
lake env lean reverse-search/Bounds.lean
python3 -I reverse-search/scan.py
python3 -I reverse-search/test.py
```

The `benelux-43` command replays the proof of the exclusion and the prime valuation statement from an empty kernel. `Bounds.lean` lists the axioms for those theorems and the reduction. Both Python commands use only the standard library.

| Stage | Count |
| --- | ---: |
| Square rows | 47,034 |
| Cube rows | 258,500 |
| Pairs with a specified gap passing the congruences and coprimality test | 5,468,116 |
| Also satisfying $K^2\le 4L$ | 2,629,331 |
| Also passing the remainder test | 0 |

## What the scan checks

Write $X_s=x+s$ and $Y_s=y+s$ for $0<x<y$ and $s=0,1,2$. Assume equality of prime supports at each position. The hypotheses are $Y_i\mid X_i^2$, $Y_j\mid X_j^3$, $Y_k\mid X_k^7$ in any order, and $X_s\mid Y_s^{43}$ at every position.

Set $K=X_i^2/Y_i$ and $L=X_j^3/Y_j$. The [height bound](../Three/BeneluxNextHeight.lean) gives $y<2^{1027}$. The joint gcd comparison gives

$$
x^{154680}R^{38400}S^{25500}<2^{3264000}y^{123240}.
$$

The two residual factors $R,S$ are specified in the table. The search uses positive integer multipliers $I,J$.

| Condition | Square row | Cube row |
| --- | --- | --- |
| Base | $2\le A\le232$ | $2\le C\le3530$ |
| Divisor | $D\mid A^{41}$ | $E\mid C^{41}$ |
| Quotient | $K=A^{85}I/D^2$ | $L=C^{128}J/E^3$ |
| Residual | $R=DI^{42}$ | $S=E^2J^{42}$ |
| Range | $2^{47}\le K<2^{654}$ | $2^{114}\le L<2^{1495}$ |
| First alternative | $KR^8<2^{710}$ | $LS^{12}<2^{1603}$ |
| Second alternative | $K<2^{193}$ and $R<2^{91}$ | $L<2^{414}$ and $S<2^{137}$ |

Each row must satisfy at least one of its two alternatives. [The scan](scan.py) bounds the divisor with integer roots. For example, the first alternative for a square row amounts to $A^{85}I^{337}D^6<2^{710}$. For the second, $DI^{42}<2^{91}$ gives an upper bound on $D$. If even that upper bound makes $K$ too large, discard this alternative. Both divisor bounds are nonincreasing in the multiplier. The loop ends when neither alternative admits a positive divisor.

For each gap $d=1,2$, require $\gcd(A,C)=1$, $dL\equiv d^3\pmod A$ and $dK\equiv\pm d^2\pmod C$. Finally $K^2\le4L$ and $\lfloor L/K\rfloor$ must be within seven of a multiple of $A^{43}/D$.

[The second implementation](test.py) grows divisors by partial products, compares both row multisets, checks the congruences directly and counts multiples in the closed interval of radius seven. For its finite multiplier loops, $I\ge5$ or $J\ge10$ already violates both alternatives at the respective lower quotient bounds.
