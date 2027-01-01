# Erdős–Woods for four consecutive integers

**The $k=4$ case of the Erdős–Woods conjecture is fully verified in Lean 4.**
The sets of prime divisors of four consecutive integers, given in order,
determine the starting integer uniquely.

The proof follows the argument contributed by **justin** in
[Hexagon 2612.04228v2](https://hexagonmath.org/2612.04228v2)
(December 19, 2026). This formalization proves the spectral comparison
needed for the argument and checks the finite cases in Lean.

[Main theorem](src/FourBound.lean) · [Proof guide](Proof.md) · [Independent statements](Reference.lean) · [Verification](#verification) · [Credits](NOTICE.md)

## The theorem

Write $P(n)$ for the set of distinct prime divisors of $n$. For natural
numbers $x$ and $y$, if $P(x+i)=P(y+i)$ for $i=0,1,2,3$, then $x=y$.

```lean
theorem ErdosWoods.four_explicit :
    ∀ x y : ℕ, (∀ i < 4, (x + i).primeFactors = (y + i).primeFactors) → x = y
```

This proves an **upper bound of four**. Two terms fail because $(2,3)$ and
$(8,9)$ have the same prime sets in order. [Applications.lean](Applications.lean)
proves that the minimum sufficient length is either three or four. Whether
[three terms suffice](https://www.erdosproblems.com/850) remains open here.

The theorem includes zero. Lean defines `Nat.primeFactors 0` to be empty.
The [divisibility formulation](Applications.lean) also covers zero, where
every prime divides it.

## Three consecutive integers

Suppose $x<y$ and every prime dividing $y+i$ also divides $x+i$ at each
offset $i=0,1,2$. This includes a pair of different starts with identical
prime sets. For $N=y+1$, the larger middle term, the Lean proofs give

$$
2^{56}<y \qquad\text{and}\qquad \ln N<\frac{7}{12}\,2^{214{,}723}.
$$

The [lower bound](lower/README.md) uses a finite search certified in Lean.
The [upper bound](three/README.md) improves the exponent $31{,}403{,}743$
of [justin’s three-term preprint](https://hexagonmath.org/2612.05329v1).
The [original cutoff](three/Three/Cutoff/Main.lean) and the
[improvement](three/Three/MeanScale/Main.lean) are both formalized.

[Interval.lean](Interval.lean) combines the estimates. It also proves that
three terms suffice exactly when there is no match with
$0<x<y$, $2^{56}<y$ and $y+1<2^{2^{214{,}723}}$. This finite range is
far too large for direct search.

For equal prime sets, the [relative estimate](Match/README.md)
also relates $y+1$ directly to $x+1$. If the three smaller terms
divide their larger counterparts, the middle term $y+1$ cannot
divide $(x+1)^9$.

This bound combines a [single angular interval](three/Three/Levels/Joint.lean)
and a [Sylvester determinant](three/Three/Bridge/SylvesterEstimate.lean)
with the [two-scale comparison](three/Three/Decoupled/Criterion.lean).
The [proof guide](three/README.md#how-the-exponent-decreases) explains how
the numerical estimates give the new exponent.

A [necessary condition for a matching triple](three/README.md#a-strict-inequality-for-matching-triples)
is now verified. For $0<x<y$ there must be three distinct primes $p_s\mid y+s$
whose multiplicities satisfy

$$
\sum_{s=0}^2 \frac{v_{p_s}(x+s)}{v_{p_s}(y+s)}<1.
$$

In particular, if $y+s\mid(x+s)^{e_s}$ at all three positions, then
$\sum_s 1/e_s<1$. This rules out all permutations of $(2,3,6)$,
$(2,4,4)$ and $(3,3,3)$. The full three-term problem remains open.

[An unrestricted parity result](three/README.md#square-classes-of-matching-entries)
shows that some prime $p\ge11$ changes multiplicity parity at one
of the three positions. The product $(x+i)(y+i)(x+j)(y+j)$ cannot be
a square for any $0\le i<j<3$, and the product of all six entries
cannot be a square either. These results require no bounds on the
forward or reverse powers.

[If only one odd prime changes parity](three/README.md#if-only-one-odd-prime-changes-parity),
the squarefree parts of the three column products are $1,2,p$ in
some order. Lean shows $p\ge31$, rising to $73$ when the starts agree
modulo 8 and to $241$ when they also agree modulo 5.

For every matching pair of positive triples, [quadratic reciprocity](three/README.md#residues-of-matching-triples)
forces the starts to agree modulo 8 or to have residues 0 and 6 in some order.

The [reverse divisibilities](three/README.md#divisibility-in-the-reverse-direction)
also give an obstruction. Suppose $y+s\mid(x+s)^4$ at all three positions.
If $x+s\mid(y+s)^{f_s}$ with $f_s>0$, then

$$
\sum_{s=0}^2\frac{1}{4f_s-1}<
\begin{cases}125/462 & y\text{ even},\\25/99 & y\text{ odd}.\end{cases}
$$

For example, this excludes reverse exponents $(2,3,7)$ in every order.

The [mixed forward powers](three/README.md#mixed-forward-powers)
give further restrictions. If the forward exponents are $(2,3,7)$
in any order, a matching triple must have $y>2^{87}$. Its corresponding
reverse exponents must be at least $(7,14,24)$, with at least one
reaching **44**. In fact, [Lean proves](three/Three/BeneluxScanExclusion.lean)
that some prime $p$ and position $s$ satisfy

$$
v_p(x+s)>43v_p(y+s)>0,\qquad p^{44}\mid x+s.
$$

The [finite proof](three/README.md#excluding-the-common-reverse-exponent-43)
checks 37 intervals of possible cube bases in Lean's kernel. It covers
all six placements of the forward exponents. The two [Python searches](three/reverse-search/README.md)
can reproduce the calculation independently.

The maximum reverse exponent must reach **45** unless $y$ is even and
$\prod_{s=0}^2\gcd(x+s,y+s)=2(y-x)$. If the maximum is 44, then
$y<2^{2324}$ and [both starts](three/README.md#when-a-reverse-exponent-must-reach-45)
must be $0$ or $6$ modulo 8.

If the maximum is 44, [Lean proves](three/README.md#restrictions-at-reverse-exponent-44)
that at most one prime at one position can keep the same positive
multiplicity. It must occur just once on each side.

* If $x\equiv y\pmod8$, the unchanged prime is 2 at one endpoint
  and $y<2^{1222}$.
* If $x\not\equiv y\pmod8$, the only possible unchanged prime is 3
  at the square or cube position.

For forward $(2,4,5)$ the individual bounds are $(3,7,8)$ and the maximum
is at least 11, rising to 14 for odd $y$.

For a matching triple in which each smaller entry divides the square of
its partner, [no forward cube can hold](three/README.md#three-reverse-squares).
There must then be three distinct primes $p_s\mid y+s$
satisfying $v_{p_s}(y+s)>3v_{p_s}(x+s)$, one at each position.

These reverse squares also exclude [fourth powers at both endpoints](three/README.md#fourth-powers-at-both-endpoints).

A [bound on primes in two-term gaps](three/README.md#a-possible-route-through-two-consecutive-positions)
would settle the three-term equality problem. Lean proves that bound through
one billion, above an explicit threshold and for every multiplicatively
dependent pair. The [divisibility tests](three/README.md#divisibility-restrictions-on-an-exception)
exclude the entire mixed fourth-power case. A violation satisfying both
$b\mid a^3$ and $b+1\mid(a+1)^3$ must obey
[all three cubic estimates](three/README.md#when-both-larger-entries-divide-cubes).
In particular, $b^2<4030000a^3$ or $b^{15}<25a^{23}$.
The [remaining interval](three/Benelux/Range.lean) is finite.
A separate [computational search](three/benelux-search) found no violation
through $2^{64}-2$. The general inequality remains open.

[A weaker sufficient condition](three/README.md#using-the-two-overlapping-pairs)
keeps only the gap primes that also divide the outside neighbour.
Write $R(n)$ for the product of the distinct odd primes of $n$ and
$F(a,b)$ for the product of the primes dividing $b-a$ but neither
$b$ nor $b+1$. It suffices to prove

$$
\gcd(F(a,b),b+2)\le R(b),\qquad
\gcd(F(a,b),b-1)\le R(b+1)
$$

for positive two-term matches $a<b$ with $6\mid b-a$.
Lean verifies the reduction. The two inequalities remain open.

A [second criterion](three/README.md#a-size-criterion-using-odd-parts-of-gcds)
uses the whole odd part of each endpoint gcd. For any counterexample,
one of two explicit expressions must exceed its threshold in absolute
value for every choice of powers. Finding powers that always meet
both thresholds on two-term matches remains open. The two searches
are [finite for any one pair](three/README.md#finite-searches-for-a-fixed-pair),
with an impractically large general upper bound.

There is also a [single sufficient inequality](three/README.md#a-single-inequality-at-the-first-orders).
Write $g=\gcd(a,b)$ and $h=\gcd(a+1,b+1)$. It would suffice to show

$$
17(b-a)^2\le18\min(g,h)^2\gcd(a^2,b)\gcd((a+1)^2,b+1)
$$

for all two-term matches with $1<a<b$ and $6\mid b-a$.
Lean proves the reduction and verifies the inequality for several
families. The general inequality remains open.

Lean also verifies a [weaker size criterion](three/README.md#a-relaxed-size-criterion-on-a-finite-interval).
The [combined theorem](Interval.lean) reduces the three-term problem to
one inequality on two-term matches with
$2^{56}<b<2^{2^{214723}}$, $6\mid b-a$ and $\min(g,h)<3(b-a)/(gh)$,
with further exclusions for squares, cubes and fourth powers.
The [sharper version](three/README.md#sharpening-the-test-with-a-cubic-gcd)
uses $\gcd(Y-X,X^3-X)$ in each column $X,Y$. The same argument
gives an exact formula for the common gap after dividing $X^3-X$ by
$\gcd(X-1,2)$ inside the gcd.

The [simpler reduction](three/README.md#comparing-ordinary-gcds) uses
$Q(s,t)=\gcd(s,t)^4$, doubled when $4\mid t$. On the same filtered interval
it suffices to prove

$$
Q(a+2,b+2)\le Q(a,b),\qquad Q(a-1,b-1)\le Q(a+1,b+1).
$$

Every matching pair passing the cubic test passes these comparisons.
The [filtered reduction](three/README.md#further-restrictions-on-the-gcd-comparisons)
restricts the test to $D=(b-a)/(gh)\ge4$ and $\min(g,h)^4<32D^4$, with further
conditions when a column divides. The comparisons remain open in general.

A [lower bound on the gap](three/README.md#when-all-three-entries-divide)
concerns matching triples with $1<x<y$ and $x+i\mid y+i$ for $0\le i<3$.
In that case Lean proves $x\ge1000$ and

$$
2(y-x)=s x(x+1)(x+2)\quad\text{for an integer }s\ge1155.
$$

In particular, [the cubic gap bound](three/Three/BeneluxDividing.lean)
is [strict](three/Three/BeneluxEvenRank.lean), so $y-x>577x(x+1)(x+2)$. The theorem `dividing_interval` in [Interval.lean](Interval.lean) also proves
that $s+1$ has at least three distinct prime factors and $s\ne2(1+p^j)$
for every prime $p$.

Write $X=x+1$ and $Y=y+1$. For matching prime sets alone, the
[relative height bound](Match/Power.lean) gives

$$
\log Y\le 3.596992\log X+20.345,\qquad Y^5<2^{147}X^{18}.
$$

Combining this estimate with the three divisibilities gives a
[tenfold increase at some center prime](Match/Ten.lean). There is a
prime $p\mid X$ with

$$
v_p(Y)\ge 10v_p(X).
$$

This concerns the exponent of a single prime. It does not imply
$Y\ge X^{10}$. If $Y\mid X^{10}$, the largest ratio is exactly ten
and $X<2^{47}$. For every prime attaining ten, the full power
$p^{v_p(X)}$ [divides the same integer](Match/TenDefect.lean)

$$
D=\frac{X}{\gcd(X,X^{10}/Y)},\qquad 1<D\le23170.
$$

The [proof guide](Match/README.md#a-tenfold-center-valuation) explains
the argument and the remaining equality case.

| Smaller center $X$ | Largest center ratio |
| --- | ---: |
| Any admissible $X$ | $\ge10$ |
| $X\ge2^{47}$ | $>10$ |
| $X\ge2^{85}$ | $>11$ |
| $X\ge2^{285}$ | $>13$ |
| $X\ge2^{606}$ | $>14$ |
| $X\ge2^{4398}$ | $>15$ |

Let $P$ be the [product of the full prime powers of $X$](Match/README.md#how-much-of-the-center-grows-tenfold)
at every prime whose ratio is at least ten. Put
$E=Y/\gcd(Y,X^{10})$. The corresponding part of $Y$ is exactly
$P^{10}E$. Lean proves

$$
3\le P,\qquad P^5<2^{59}X,\qquad X^8<2^{1080}E^{13}.
$$

In particular, $X\ge2^{720}$ forces $E>\sqrt X$. If also $P^{20}\le X$,
[some prime of $P$](Match/HighTrade.lean) has ratio greater than twenty.
At $X\ge2^{5324}$ the [weighted average](Match/HighAverage.lean)
over primes of $P$, with weights $v_p(X)\log p$, exceeds thirteen.
The argument still allows a small $P$ if the ratios are large enough.

The bound at $2^{285}$ comes from a [quantitative estimate](Match/ThirteenJump.lean).
If $B>0$ and $Y\mid B X^{13}$, then $X^8<2^{2280} B^{25}$.
This controls how much of $Y$ must lie above the thirteenth power even
when the valuation ratios have no prescribed upper bound.

A prime with exponent one in $Y$ also occurs exactly once in $X$.
For the product $S$ of these primes, [Lean proves](Match/MixedThreshold.lean)
$X<2^{327}S^{10}$. If no prime goes from exponent one to two, the
constant [drops to $2^{324}$](Match/ConcentratedSupportPower.lean).
Already at $X\ge2^{70}$ some prime has the
[same exponent one or two in both centers](Match/MixedNeutral.lean).

For $X=p^a L$ with $p$ prime and $a\ge1$, put $F=E/p^{v_p(E)}$.
If $L=t p^k\pm c$ with $0\le t<2^{125}$ and $c\ge1$, then
[Lean proves](Match/ExcessNear.lean) $X<2^{392}(c^2 F)^5$.
For $c=1$ these [two ranges](Match/README.md#strict-growth-away-from-one-prime)
force some $q\ne p$ with $v_q(Y)>10v_q(X)$, for any number of primes in $L$.

| Range of $t$ | Sufficient size of $X$ |
| ---: | ---: |
| $t<2^{55}$ | [$2^{217}$](Match/StrictNear.lean) |
| $t<2^{125}$ | [$2^{392}$](Match/ExcessNear.lean) |

In the first range $X\ge2^{235}$ even forces $F\ge52$.
For general $X$, if $F=1$ and $p$ reaches tenfold growth,
[at most one larger partner](Match/SharedUnique.lean) is possible for
fixed $X,p$ when $p^{v_p(X)}\ge1024$ or $X\ge2^{5338}$.
These conditions leave the general all-dividing case open.

**Whenever $Y/X=p^j$ is a prime power, there is a prime $r\ne p$
occurring exactly once in both $X$ and $Y$.** This
[theorem](Match/PrimeQuotient.lean) applies at every size and with
any number of center primes. In particular $X=p^a L^m$ forces $m=1$,
even for composite $L$. [The proof](Match/README.md#prime-power-quotients)
combines upper estimates on the gap with finite checks in the Lean kernel.

If $X\ge2^{80}$, the [proper divisors of $V=Y/X$](Match/OrbitDivisors.lean)
are pairwise distinct even up to sign modulo $\operatorname{lcm}(x,x+2)$.
For $X$ with at most three distinct primes, the
[number of larger partners](Match/OrbitPacking.lean) is at most the
number of these primes at this height.

For a center $X=p^a q^m$ with distinct primes and positive exponents,
[at least one prime is greater than 255](Match/TwoSmall.lean).
**There is no all-dividing match if $q^m=t p^k\pm c$ for $k\ge1$
and positive odd $t,c$ with $tc\le15$.** The
[proof](Match/TwoDistance.lean) covers both signs and both orders
of the primes, including the case $q^m=p^k\pm1$.
The [proof guide](Match/README.md#testing-two-prime-centers-by-remainders)
explains the finite checks and the one exceptional center.

Order the primes so that $p<q$. For $X\ge2^{40}$,
[the larger prime occurs once](Match/README.md#how-often-the-larger-prime-can-occur)
and there is at most one larger partner. More precisely,

$$
m=1,\qquad p^a<q,\qquad X^4<2^{59}q^5,\qquad q>2^{20},\qquad Y=Xp^j.
$$

For $X\ge2^{200}$, we also have [$q>2^{48}s$](Match/TwoStructure.lean)
and $2j\mid\gcd(\varphi(x),\varphi(x+2))$.
For $X\ge2^{324}$ the [stronger bound](Match/TwoPeriods.lean)
$q>2^{98}s$ also holds.

The [count for all-dividing pairs](Match/README.md#counting-all-dividing-pairs)
allows the excess to be distributed arbitrarily. Below $X=2^n$ there
are at most $2^{\lfloor 3n/4\rfloor}$ pairs for $n\ge1000$ and at most
$2^{\lfloor 2n/3\rfloor}$ for $n\ge4096$, including all larger partners.
Whether any such pair exists remains open.

[Each endpoint](Match/EndpointJumps.lean) has a prime with exponent
ratio greater than seven. [At least one endpoint](three/README.md#eleventh-powers-at-the-two-endpoints)
has a ratio greater than eleven. For $X\ge2^{1217}$, [at least one
ratio exceeds seventeen at an endpoint](Match/Height.lean).
The [proof guide](Match/README.md) gives the full table, including
the separate endpoint thresholds, and [rebuild instructions](Match/README.md#verification).

If $Y\mid X^{10}$, the [tenth-power argument](three/README.md#when-the-center-divides-a-tenth-power)
forces a repeated prime factor in $s/2-1$ for even $s$, or in $s-2$ for odd $s$.

[No two of the three quotients are cubes](three/README.md#excluding-two-cubes-at-any-two-positions).
The proof combines a residue certificate below 1,000 with a cubic approximation
argument above that threshold, including 1,000. If two quotients are $a^m,b^n$,
then $\gcd(m,n)$ is coprime to 6. [The exponents are coprime](three/README.md#which-exponents-can-be-shared)
when $64(y-x)\le x^{11}$. The proof uses no upper bound on $y$ to exclude two cubes.

At least [four distinct primes](three/README.md#prime-counts-and-simultaneous-divisibility)
divide $x(x+2)$ and at least six divide $x(x+1)(x+2)$. In particular, when
$x$ is even at least one endpoint has two distinct odd prime divisors.
A [separate Python search](three/README.md#a-separate-numerical-extension-to-10000)
found no surviving starts from 1,000 through 9,999. The Lean proof for all
smaller starts covers $x<1000$.

These [restrictions](three/README.md#when-all-three-entries-divide)
leave the general case of three divisibilities open.

The absolute upper and lower bounds build separately from the four-term proof.
The [relative bounds](Match/README.md#verification) use both the four-term
project and some of the three-term modules.
Follow the [lower](lower/README.md#build) and
[upper](three/README.md#rebuild-and-verify) instructions. To check the
combined result after both builds, run this from the repository root.

~~~sh
cd three
lake env sh -ec '
  export LEAN_PATH="../lower/.lake/build/lib/lean:$LEAN_PATH"
  lean -j2 -s65536 -R .. -o .lake/build/lib/lean/Interval.olean ../Interval.lean
  lean -j2 -s65536 --run Three/MeanScale/Verify.lean interval
'
~~~

The first Lean command checks the eleven theorems and prints their axioms.
The second replays the new declarations over the two imported bounds
and checks `ordered_interval`, `ordered_interval_iff`, `fourth_reverse`,
`no_fourth_cube`, `no_reverse_ten`, `no_outer_fourths`, `dividing_interval`, `size_interval`,
`refined_size_interval`, `score_interval` and `filtered_score_interval` against their
[independent statements](three/Three/MeanScale/Reference.lean). This
assumes the lower and upper bounds have already been verified separately.
To replay all dependencies from an empty kernel in one run, replace
`interval` with `interval-full`. Repeating the computations in the
lower bound can take several hours.

## Why four terms suffice

The strengthened estimate, [`ErdosWoods.four_percent`](src/PercentBound.lean), states
that for every positive integer $y$,

$$
y^{101} < \operatorname{rad}\bigl(y(y+1)(y+2)(y+3)\bigr)^{100}.
$$

The estimate with exponent $101/100$ strengthens the $1001/1000$ bound
in [justin’s four-term paper](https://hexagonmath.org/2612.04228v2).
The proof uses the same six spectral inputs with new numerical certificates.
[`ErdosWoods.four_radical`](src/FourBound.lean) retains the original bound.

The radical is the product of the distinct primes dividing its argument.
Suppose $0<x<y$ and every prime dividing $y+i$ also divides $x+i$ at
the corresponding position. Then every prime in the radical divides
$y-x$, so the radical itself divides $y-x$. This is impossible because
the estimate makes the radical greater than $y$. If $x=0<y$, the entries
at offset one already distinguish the two blocks.

The [proof guide](Proof.md) explains the six ratios used in the spectral
argument. [SpectralRows.lean](src/SpectralRows.lean) proves the
independent-orders comparison for these ratios. The finite calculation
uses a different subdivision from the paper, with an initial interval,
38 further bounded intervals, and a final unbounded interval.
[PercentPower.lean](src/Grid/Comparison/PercentPower.lean)
combines them.

## Verification

All 2,703 Lean modules under `src/` compiled with **Lean 4.34.1**.
The [kernel verifier](VerifyFour.lean) replayed 175,099 declarations
starting from an empty kernel and checked the following six theorems
against [independently written statements](Reference.lean).

| Theorem in `ErdosWoods` | Conclusion |
| --- | --- |
| `four_explicit` | Four prime sets determine any natural start. |
| `four_percent` | The radical satisfies the stronger bound with exponent $101/100$. |
| `four_radical` | The radical satisfies the original bound with exponent $1001/1000$. |
| `four_one_sided` | For $0<x<y$, some prime divides $y+i$ but not $x+i$ for some $i<4$. |
| `separates_four` | Four prime sets determine any positive start. |
| `erdos_woods_via_four` | A sufficient length exists, witnessed by four. |

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
The verifier loads the reference statements separately, checks shared
definitions and the standard axioms, and rejects unsafe or partial
dependencies. After replay it asks the kernel to accept each proof
at the corresponding reference type.

### Reproduce the verification

Use Git, Python 3.11 or later and [Elan](https://github.com/leanprover/elan).
The repository pins the Lean toolchain and Mathlib revision.

```sh
git clone --branch three-single-interval https://github.com/troyjlee/erdos-woods.git
cd erdos-woods
lake exe cache get
python3 -I build.py
```

The cache supplies Mathlib and its dependencies. [build.py](build.py)
compiles the included sources, then runs the kernel verifier. Allow
several hours. The default uses at most two concurrent Lean processes.
Use `-j1` to reduce memory use. Rerun the build command to resume after
an interruption. Logs are in `.lake/four-logs/`.

To repeat the kernel check after a successful build, run
`python3 -I build.py --verify-only`. To recompile all project modules
and repeat the check, run `python3 -I build.py --rebuild`.

### Use the theorem

After the build, save this as `Example.lean` and run `lake env lean Example.lean`.

```lean
import FourBound

example {x y : ℕ} (h : ∀ i < 4, (x+i).primeFactors = (y+i).primeFactors) :
    x = y := ErdosWoods.four_explicit x y h

#print axioms ErdosWoods.four_explicit
#print axioms ErdosWoods.four_percent
#print axioms ErdosWoods.four_radical
```

The following additional files can be checked separately with
`lake env lean <filename>`.

* [Applications.lean](Applications.lean) proves the divisibility and
  one-based versions, the result for all longer blocks, and the bounds
  on the minimum length.
* [Sharper.lean](Sharper.lean) gives stronger exponents for large starts.
* [Robust.lean](Robust.lean) shows that four positions still determine
  the start if primes in $S$ are ignored and $(\prod_{p\in S}p)^{100}\le\max(x,y)$.
  It also proves restrictions on the neighbours of a three-term match.

## Attribution

Troy Lee directed this project. OpenAI Codex developed the Lean
formalization. The mathematical argument comes from [justin’s paper](https://hexagonmath.org/2612.04228v2),
published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The project uses [OpenAI’s spectral height work](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex)
and the corresponding Lean library sources distributed in
[Mingze Gao’s five-term release](https://github.com/JonahGao786/erdos-woods-lean/releases/tag/v1.0.0).
The four-term proof is independent of Gao’s five-term theorem.

See [NOTICE.md](NOTICE.md) for source revisions, the modification to
the upstream Wiener file, and further credits. The Lean project is
distributed under the [Apache License 2.0](LICENSE).
