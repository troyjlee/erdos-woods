# A reading guide to the four-term proof

The symbols here refer to the files in the exported project, under
`src/`. Write $B(y)=y(y+1)(y+2)(y+3)$ and
$R(y)=\prod_{p\mid B(y)}p$, counting each prime once.
All logarithms are natural.

## From the radical to uniqueness

Suppose $0<x<y$ and every prime dividing $y+i$ also divides $x+i$
for $i=0,1,2,3$. Then each prime dividing $B(y)$ divides $d=y-x$.
Since distinct primes are coprime, $R(y)\mid d$. But $d<y$ and the
proved strict inequality $y^{e+1}<R(y)^e$ gives $y<R(y)$. This even
gives a prime present at the larger start and absent at the smaller
one. At $x=0$, the term at offset one compares $1$ with $y+1>1$.

The Lean proof goes through `supported_iff_rad_dvd` in `Grid/Comparison/Windows.lean`
and `one_sided` in `Grid/Comparison/ThousandMain.lean`.
Here $e=100$. [PercentPower.lean](src/Grid/Comparison/PercentPower.lean)
proves this stronger estimate and deduces the paper’s bound at $e=1000$.

## What has to be shown on an interval

Write $v_i(p)=v_p(y+i)$ and let
$$
 D_t(y)=\prod_{i=0}^3\prod_{p\mid B(y)}p^{\max(v_i(p)-t,0)}.
$$
Only the copies of $p$ beyond the first $t$ in a given term enter
$D_t$. For a bounded interval take $t=g-1$. The analytic proof supplies
nonnegative constants $H,A,F,u,v$ and a charge $c_p$ for each prime
in the block such that, for $(w_0,w_1,w_2,w_3)=(u,v,v,u)$,
$$
 H\log y\le F+\sum_{p\mid B(y)}c_p\log p,\qquad
 c_p+\sum_i w_i\min(v_i(p),t)\le A .
$$
These are exactly the two parts of `Profile.Estimate` in `Grid/Comparison/FourHeight.lean`.
Weight the second inequality by $\log p$ and sum. Since
$\sum_p v_i(p)\log p=\log(y+i)\ge\log y$, one obtains
$$
 (H+2u+2v)\log y\le F+A\log R(y)+\max(u,v)\log D_t(y).
$$

For the bounded intervals a separate proof gives $D_t(y)\le y$.
On the unbounded interval $u=v=0$, so no such estimate is needed.
For an interval starting at $L$, it therefore suffices to check
$$
 s=e\big(H+2u+2v-\max(u,v)\big)-(e+1)A>0,
 \qquad eF<s\log L .
$$
Indeed, $R(y)^e\le y^{e+1}$ would imply $s\log y\le eF$.
`Profile.Estimate.passes` formalizes this step. The integer entries
in `Grid/Comparison/ThousandData.lean` come with rational
certificates for the comparisons against $\log L$.
`ThousandSchedule.lean` in that directory checks the entries and their joins.

## How the arithmetic is certified

The direct check through $25729^4-3$ is in
`Grid/Comparison/ScreenBound.lean`. The later closed intervals have
upper endpoint $P^g-3$ and the next one starts at $P^g-2$.
If $D_{g-1}(y)>y$, `FourPrefix.lean` produces a prefix of prime factors,
ordered from large to small, ending with a prime $p$. Writing $a$ for
the part before $p$, one has
$$2\le a\le P,\qquad a^g\le y+3<(ap)^g.$$

For each prime $q$ in $ap$, its full power $q^{g v_q(ap)}$ divides
one of the four entries. Choosing the entry for each $q$ determines a
residue class modulo $(ap)^g$. The upper bound on $y+3$ allows at most
one candidate for each choice. `CRTVisit.lean` checks the branches,
and `CRTPairs.lean` proves a modular test that eliminates many
pairs before branching. `CRTExcess.lean` verifies the final comparison.
The generator proposes certificates. Each page uses kernel reduction
to check them, and `CRTSound.lean` proves that the checks cover the
entire interval.

## Where the charges come from

The six rational numbers in `Grid/Comparison/SixRows.lean` are
$$
 \frac{3}{y+3},\quad -\frac{3}{y},\quad
 \frac1{(y+1)^2},\quad -\frac1{y(y+2)},\quad
 \frac1{(y+2)^2},\quad -\frac1{(y+1)(y+3)} .
$$
The first pair is reduced by 3 when $3\mid y$. For each ratio $z$,
write $|z|=a/b$ in lowest terms. The two local inputs are the valuations
of the numerator of $1-z$ and of $ab$, read from the $v_i(p)$ with
a correction for the prime 3. For example,
$1-1/(y+1)^2=y(y+2)/(y+1)^2$. In each of the last
two pairs of ratios, passing to the negative ratio interchanges the
denominator $b$ and the numerator of $1-z$. There $a=1$, so this also
interchanges the two local inputs. For the first pair put $g=\gcd(y,3)$.
The denominator and the numerator of $1-z$ exchange $y/g$ and $(y+3)/g$,
while $a=3/g$ stays fixed. The extra factor of 3 in $ab$ when $3\nmid y$
accounts for the correction.

The comparison gives an upper bound on a sum of local contributions
for each ratio. `RowEstimate` in `Grid/Comparison/SixCollect.lean`
states it precisely. `AllRows.six` converts the six bounds to the
form in `SixSum.lean` with a common allowance for prime corrections.
The row weights have the form $(\lambda,\mu,\nu)$ in `SixCosts.lean`. In the
displayed order the multipliers are $(\lambda,\lambda,\mu,\nu,\mu,\nu)$. For $p\ge5$ at
most one $v_i(p)$ is positive. For 2 and 3 the calculation includes
the possible overlaps. `SixWitness.lean` checks the resulting
charge bounds, with decreasing local losses allowing finite tables.

## Why the comparison holds

The proof specializes the independent-orders argument to the four
sizes $8,16,32,50$. It works in a splitting field for $X^{12}-z$ and
uses the two embeddings of $\mathbb Q(\sqrt3)$. The paired orders
are $12i+k$ and $12i+12-k$, with $k=1$ or $5$. The finite list and its
weights are in `Grid/Comparison/SixBands.lean`.

A point to check is that the local bounds and the global average use
the same family of trials. In `SpectralCalibration.lean`,
`TrialPack.calibration` produces all seven estimates for a single
choice. `SpectralJointSynthesis.lean` adds them. The prefix,
width, scaling and deduction terms cancel, leaving an error at most
$7\delta$. `SpectralCalibrated.lean` supplies those choices for every
$\delta>0$. The passage to the exact inequality is in
`SpectralTransferTrials.lean`.

`SpectralRows.lean` proves `rowTransfer`, then `benchmarkBound` and
`spectralHeight`. These supply `AllRows`. The last deduction in
`FourBound.lean` therefore takes no analytic hypothesis.
The [source notes](NOTICE.md) give the mathematical references.
