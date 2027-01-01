# Relative size and prime exponents for matching triples

Let $x,y$ be nonnegative integers with the same sets of prime divisors at
each of the three positions. Write $X=x+1$ and $Y=y+1$ for the centers.
[Power.lean](Power.lean) gives a relative bound for every such match,

$$
\log Y\le 3.596992\log X +20.345,\qquad
Y^5<2^{147}X^{18},\qquad Y^{67}<2^{1967}X^{241}.
$$

The logarithms are natural. These estimates use the spectral inequalities
from the [four-term project](../src/FourBound.lean) with information about
just three positions. They require neither $x<y$ nor divisibility.

## When each smaller term divides the larger one

Now assume $x<y$ and $x+i\mid y+i$ for $i=0,1,2$. For a prime $p$
dividing $X$, call $v_p(Y)/v_p(X)$ its center ratio. Define the two
endpoint ratios in the same way, using primes of $x$ and $x+2$.
Each entry bounds the largest ratio in that column from below. Each row
applies from the indicated value of $X$ onward.

| $X$ at least | Center | Each endpoint | At least one endpoint |
| ---: | ---: | ---: | ---: |
| Any admissible $X$ | $\ge10$ | $>7$ | $>11$ |
| $2^{47}$ | $>10$ | $>7$ | $>11$ |
| $2^{85}$ | $>11$ | $>7$ | $>11$ |
| $2^{128}$ | $>11$ | $>8$ | $>11$ |
| $2^{285}$ | $>13$ | $>8$ | $>11$ |
| $2^{394}$ | $>13$ | $>9$ | $>11$ |
| $2^{606}$ | $>14$ | $>9$ | $>11$ |
| $2^{905}$ | $>14$ | $>10$ | $>11$ |
| $2^{1217}$ | $>14$ | $>10$ | $>17$ |
| $2^{4398}$ | $>15$ | $>10$ | $>17$ |
| $2^{22000}$ | $>15$ | $>11$ | $>17$ |

Take the prime given by [ThirteenJump.lean](ThirteenJump.lean) for
$2^{285}\le X<2^{606}$ and by [All.lean](All.lean) elsewhere. In each
range a single prime witnesses the applicable center bounds. [EndpointJumps.lean](EndpointJumps.lean)
gives distinct witnesses at the two ends. The last column combines the
[simultaneous eleventh-power exclusion](../three/Three/BeneluxEndpointEleven.lean)
from the three-term project with [Height.lean](Height.lean).

The [tenfold bound](Ten.lean) implies $Y^3\nmid X^{29}$.
If $Y\mid X^{10}$, the maximum ratio is exactly ten and $X<2^{47}$.
The general all-dividing case remains open. These ratios constrain
individual primes. A large ratio at one prime need not force a comparable
ratio of $\log Y$ to $\log X$.

## Why the ninth power is impossible

Write $U=y/x$, $V=Y/X$ and $W=(y+2)/(x+2)$. The earlier arithmetic
argument gives $2(y-x)=sxX(x+2)$ for an integer $s\ge1155$, so
$2V=2+s(X^2-1)$.

1. Suppose $Y\mid X^9$. The [degree-fifteen argument](../three/README.md#a-two-sided-bound-in-the-ninth-power-case)
   gives $X^{71}<Y^{15}$. Cubing the relative fifth-power bound gives
   $X^{17}<2^{441}$, hence $X<2^{26}$ and $Y<2^{123}$. The
   [even multiplier bounds](../three/Three/BeneluxEvenRank.lean)
   already contradict this.
2. For odd $s$, the [auxiliary integer](../three/Three/BeneluxMassBox.lean)
   $A$ satisfies $AV=(2X^2+2-s)^2$, $A\ge129$ and
   $(A+8)^{15}<2^{30}X^4$. This leaves $2^{19}<X$ and $A<481$.
   Every odd prime of $UW$ divides the positive integer $(A-25)/8\le57$.
3. [The endpoint relation](../three/Three/BeneluxMassEndpoint.lean)
   $x(U-W)=2(W-1)$ now requires $2^{18}(U-W)<W<U<2^{105}$
   with $\gcd(U,W)=1$. A [list of sixteen pairs](../three/Three/BeneluxMassTable.lean)
   covers every possible set of odd primes. In each pair Lean checks
   the assignments of prime powers to the two coprime quotients and the
   [possible shifts by powers of two](../three/Three/BeneluxMassScreen.lean).
   None gives the required proximity.

[BeneluxMassHeight.lean](../three/Three/BeneluxMassHeight.lean) proves the
contradiction given the relative fifth-power bound.
[Center.lean](Center.lean) supplies the bound for every match.

## Going beyond nine

Suppose $Y^{14}\mid X^{127}$. This implies $Y\mid X^{10}$ and
$V^{14}\mid X^{113}$. Write $N=s-2$ for odd $s$ and $N=s/2-1$ for even
$s$. In lowest terms let $N^4/V=R/D$. The exclusion of the ninth power
gives $D>1$. The [normalized equation](../three/Three/BeneluxTenthNormalized.lean)
also gives $R>N$.

The tenth-power estimates give $X<2^{65}$ and $s^3<2^{98}X$.
Since $V^{28}\mid N^{113}$, [cancellation](../three/Three/BeneluxQuarticDefect.lean)
gives $D^{28}\mid N$ and $D^{113}\mid V$. Thus $D^{112}<N^3<2^{163}$,
forcing $D=2$. Then $s=2h$, $N=h-1$, and $R=ha+2$ for a positive
integer $a$. The relation $R\mid N^4$ implies $R\mid(a+2)^4$.
Writing $AR=(a+2)^4$ gives $a\mid 2A-16$. Since $R$ is odd, $8R$
cannot be a fourth power. This [second step](../three/Three/BeneluxQuarticStep.lean)
gives $h\le8a^2$. Combining the weaker $h\le32a^2$ with $h^3<2^{95}X$ and $aX^2\le2h^2$
forces $h<2^{43}$, contradicting $2^{112}a\le h^3$.
[Fraction.lean](Fraction.lean) assembles the proof.

[The stronger argument](Ratio.lean) assumes $Y^9\mid X^{82}$. It needs a
finite calculation in addition to the preceding method. In this case
$V^9\mid X^{73}$ gives

$$
D^{18}\mid N,\qquad D^{73}\mid V,\qquad D^{72}<N^3<2^{163}.
$$

Only $D=2,3,4$ remain. For [three and four](../three/Three/BeneluxQuarticLarge.lean)
write $s/2=h/\delta$ in lowest terms, so $N=h-\delta$. The congruence for
$R$ gives $R=ha+\delta^4D$. Using the complementary integer
$(a+\delta^3D)^4/R$ yields $h\le2a^2$. This makes $V$ too small for
$D^{73}\mid V$.

For [two](../three/Three/BeneluxQuarticBox.lean), the inequality
$h\le8a^2$ gives $2^{27}\le N$, $h<2^{43}$ and $X<2^{34}$. Write
$N=2^{18}n$, $V=2^{73}C$ and $X=2^9 Z$. The
[remaining conditions](../three/Three/BeneluxQuarticCandidate.lean) are

$$
512\le n<2^{25},\quad n\equiv Z^2\pmod{64},\quad n^4=RC,\quad
n^4\bmod(2^{18}n+1)=2C,\quad R\text{ odd},\quad C>0.
$$

The [kernel calculation](../three/Three/BeneluxQuarticNineScan.lean)
uses four progressions covering the square residues modulo 64. If
$m=n^4$ and $b=m\bmod(2^{18}n+1)=2C$, then odd $R$ forces
$2(m\bmod b)=b$. Lean rules this out in 96 blocks of 65,536 values.

## Excluding the center cap of 19/2

[Half.lean](Half.lean) assumes $Y^2\mid X^{19}$, so $V^2\mid X^{17}$.
Taking $h/\delta=s/2$ in lowest terms gives $\delta=1$ or $2$,
$N=h-\delta$ and $\delta V+N=hX^2$. Again take $R/D=N^4/V$ in
lowest terms. The [power divisibilities](../three/Three/BeneluxLocatorPowers.lean)
now give

$$
D^4\mid N,\qquad D^{17}\mid V,\qquad D^2\mid X,\qquad D^{16}<N^3.
$$

The [spectral comparison](FineGap.lean) at indices 8 and 16 gives
$X<2^{43}$ and $s^3<2^{62}X$, so $2\le D<96$. The bound at index 16
uses weights 11 and 14. [The local inequality](FinePair.lean) uses the
integrality of each valuation. For example, $v_p(X)=1$ implies
$v_p(Y)\le9$ under the assumed cap.

### Bounding the two quotients for $D\ge3$

Write $R=ha+\delta^4D$ and $AR=(a+\delta^3D)^4$. For $t=\delta^3D$,
the [first search](../three/Three/BeneluxLocatorQuotient.lean) uses

$$
A\equiv\delta^8D^3\pmod a,\qquad R=\delta(a+t)+Na,\qquad
A\le\frac{(a+t)^4}{D^5a}.
$$

Here $D^5\le h$ follows from $D^{16}<N^3$. For each $a\le4t$ Lean
tests the possible values of $A$ in this residue class. None works.
Thus $(a+t)^4\le3a^4$, giving $h\le3a^3$. Since $aX^2\le4Dh^2$,
[eliminating $a$ and $D$](../three/Three/BeneluxLocatorBounds.lean)
gives $X^{96}\le2^{160}s^{89}$.

Using this in the [height comparison](FineHalf.lean) gives
$X<2^{26}$ and $s^3<2^{53}X$, hence $D\le30$ and $h<10^8$.
If $A<a$, then $a\le2^{14}$ and the residue class determines $A$.
[The second search](../three/Three/BeneluxLocatorWidths.lean)
rules out this possibility. Thus $h\le3a^2$, which implies
$X^4\le48D^2h^3$ and finally $X^3<48D^2\,2^{53}$.

### Recovering the gap from the center

Put $M=D^{17}$ and $u=X^2$. Since $M\mid V$ and $M\mid u^5$,
repeated substitution in $N\equiv(N+\delta)u\pmod M$ gives

$$
N\equiv\delta u(1+u)(1+u^2)\pmod M.
$$

For $D\ge3$ we have $0<N<10^8<M$. For each $X=D^2z$ in the
proved range, [Lean computes this unique candidate](../three/Three/BeneluxLocatorPairs.lean)
and tests $(N+\delta)u-N\mid\delta D N^4$. The
[soundness proof](../three/Three/BeneluxLocatorSound.lean) discards
$N=\delta u$ because it would give $V=X^4$, already excluded.

For $D=2$, $\delta=1$. The [further quartic descent](../three/Three/BeneluxQuarticLow.lean)
first gives $X<2^{19}$. Reapplying the height estimate and descent gives
$X<2^{17}$ and $h<2^{24}$. If $X/4$ is even, the congruence holds
modulo $2^{25}$ and again determines $N$. If $X/4$ is odd,
[Lean tests all 128 lifts](../three/Three/BeneluxLocatorLifts.lean)
of the residue modulo $2^{17}$ below $2^{24}$.
[Both cases](../three/Three/BeneluxLocatorTwo.lean) are impossible.

## From 19/2 to 67/7

Suppose $Y^7\mid X^{67}$. The previous result gives a prime $p$
with $17e<2f$, where $e=v_p(X)$ and $f=v_p(V)$. The new cap gives
$7f\le60e$. Since both valuations are integers,

$$
e\ge7,\qquad f\ge60,\qquad f\ge8e+4.
$$

The [refined spectral bound](FineSeventh.lean) applies because the
assumed cap implies $Y^5\mid X^{48}$. It yields $X<2^{43}$ and
$s^3<2^{62}X$, hence $h<2^{35}$ and $V<2^{121}$. Since $5^{60}>2^{121}$,
[only 2 and 3 remain](../three/Three/BeneluxLocatorSeventh.lean).

In both cases $p^{14}\mid N$. Write $N=p^{14}n$ and $V=p^{60}C$.
The [fifth-power congruence](../three/Three/BeneluxLocatorRecover.lean)
gives

$$
\delta^5 C+p^{10}n^5\equiv0\pmod h.
$$

For $p=3$, the bound on $X$ already gives $0<C<h$. Since $\delta$
is invertible modulo $h$, the congruence determines $C$.
[Lean checks both parities](../three/Three/BeneluxLocatorThree.lean)
for $1\le n\le8192$ using $V^2\mid N^9$ and $V\nmid N^4$.

For $p=2$, we have $\delta=1$. Since $V\mid DX^8$, the inequality
$f\ge8e+4$ implies $16\mid D$. Also $V^{14}\mid N^{60}$ implies
$D^{14}\mid N^4$. Coprimality of $D$ and $R$ gives $D^{14}<N^3$.
This time [the descent](../three/Three/BeneluxLocatorDescent.lean)
forces $a\ge D$ directly, so $X^{48}\le2^{56}h^{49}$.
The refined spectral bound then gives $X<2^{28}$ and $s^3<2^{54}X$.
Consequently $C<h$ and $h<2^{30}$. The [last search](../three/Three/BeneluxLocatorSeven.lean)
covers $1\le n\le65536$. [Seventh.lean](Seventh.lean) combines these
checks to exclude $Y^7\mid X^{67}$ at every height.

## From 67/7 to 48/5

Now suppose $Y^5\mid X^{48}$ and take the prime given by the previous
result. The inequalities $60e<7f$ and $5f\le43e$ force $e\ge5$,
$f\ge43$ and $p^3\mid D$. From $V^{10}\mid N^{43}$ we get
$D^{10}\mid N^3$. Combining its fourth power with $R^3\mid N^{12}$ by
[coprimality](../three/Three/BeneluxFifthPower.lean) gives

$$
D^{40}R^3\le N^{12},\qquad D^{40}<N^9,\qquad D^3\mid N.
$$

Since $h<2^{35}$ this yields $D<256$ and $p=2,3$ or $5$. For two and
three, the [quotient search](../three/Three/BeneluxFifthWidth.lean)
uses $2D^4\le h$ and $D^3\mid N$. It gives $a\ge4\delta^3D$.
The [first descent](../three/Three/BeneluxFifthHeight.lean)
and the [height estimates](FineOddDescent.lean) then give $X<2^{31}$
and $h<2^{29}$. For two, $\delta=1$ and the stronger first estimate
gives $h<2^{27}$ and $D<72$. Testing the single residue for $A<a$
gives $a\le A$. Now $R\ge4Dh$ yields $D^5\le2h$, and the bound
$2h\le5a^2$ yields $X^4\le3D^2h^3$. Hence $X^{20}\le2^{10}h^{17}$,
which gives $X<2^{20}$ and $h<2^{23}$.

For each surviving prime we have $X^2\le p^{43}$. Write $N=p^{10}n$
and $V=p^{43}C$. Now $0<C<h$ and
$\delta^5C+p^7n^5\equiv0\pmod h$. The
[final test](../three/Three/BeneluxLocatorFiveScan.lean) covers
49,152 rows over the three primes and their allowed parities.
[Fifth.lean](Fifth.lean) proves $Y^5\nmid X^{48}$.

## The boundary at 29/3

[Third.lean](Third.lean) proves that some center ratio is at least
$29/3$. If $Y^3\mid X^{29}$, there is a prime with

$$
(v_p(X),v_p(Y))\in\{(3,29),(6,58)\}.
$$

To see why these pairs arise, assume
$Y^3\mid X^{29}$ and exclude both pairs. All ratios are then strictly
below $29/3$ at primes with $v_p(X)\le6$. This suffices for the
[local spectral estimate](FineSeventh.lean) used at $48/5$.

Choose a prime with ratio greater than $48/5$. In terms of the
valuations $e$ of $X$ and $f$ of $V$, this gives $43e<5f$ and
$3f\le26e$. For $1\le e\le7$, the only integral solutions are
$(e,f)=(3,26),(6,52)$. These are exactly the two excluded pairs
after adding $e$ to $f$. Thus $e\ge8$ and $f\ge69$.
Again $V<2^{121}$ leaves only the primes two and three.

The [arithmetic reduction](../three/Three/BeneluxThirdPower.lean)
now gives $D^3\mid N$ and $D^4<N$. For $p=2$ we have $D\ge32$.
If $a<D$, expansion of $(a+D)^4$ forces $a=1$ and $R=(1+D)^4$.
Then $N=R-1-D\equiv3D\pmod{D^2}$, contradicting $D^3\mid N$.
The [resulting descent](../three/Three/BeneluxStrictHeight.lean)
restores $X^{48}\le2^{56}h^{49}$.
The [two searches used for 67/7](../three/Three/BeneluxThird.lean)
now apply, giving the contradiction.

### Excluding the two equality pairs

In either pair, $p^3\mid X$ and $p^{26}\mid V$. Since $V\mid DX^8$,
we also have $p^2\mid D$. Allowing both equality pairs in the
[spectral bound](FineThird.lean) gives $X<2^{43}$ and $s^3<2^{63}X$.
Thus $D^4<N<h<2^{36}$ and $D<512$.

[Lean checks the quotient residues](../three/Three/BeneluxBoundaryRows.lean)
for denominators with a square factor. The first check rules out
$a<4\delta^3D$ using $D^3\mid N$ and $D^4<h$. As in the earlier
descent this gives $X^{48}\le2^{80}s^{49}$, hence $s<2^{29}$ and
$D<160$. The [second check](../three/Three/BeneluxBoundaryWidth.lean)
rules out $A<a$. Consequently $2h\le5a^2$. The
[new height estimate](../three/Three/BeneluxBoundaryHeight.lean) gives
$X^4\le16D^2h^3$, so $X^8\le2^8s^7$. Applying the spectral bound again
gives $X<2^{22}$ and $h<2^{24}$.

Now $p^8\le D^4<h<2^{24}$ leaves only $2,3,5,7$.
For each prime and each shift write $X=p^3z$, $u=X^2$.
Since $p^{26}\mid u^5$, the congruence
$N\equiv\delta u(1+u)(1+u^2)\pmod{p^{26}}$ holds.
There is at most one admissible $N$ because $N<2^{24}<p^{26}$.
[The center search](../three/Three/BeneluxBoundaryScan.lean)
tests $V^2\mid N^9$ and $V\nmid N^4$ for that candidate.
[Boundary.lean](Boundary.lean) combines the exclusions to prove
$Y^3\nmid X^{29}$ and the strict valuation inequality.

## A tenfold center valuation

[Ten.lean](Ten.lean) proves that some prime $p\mid X$ satisfies
$v_p(Y)\ge10v_p(X)$. Suppose instead that every ratio is strictly
below ten. Since the centers have the same prime divisors, $Y\mid X^{10}$
and every prime of $X$ divides $B=X^{10}/Y$. Thus $VB=X^9$.
Write $s/2=h/\delta$ in lowest terms and $N=h-\delta$, so
$\delta V+N=hX^2$. As above, $R/D=N^4/V$ in lowest terms.

### An extra divisor of the gap

Set $g=\gcd(X,B)$, so $D=X/g$. Put $b=\gcd(D,g)$ and $Z=bD$.
Then $Z\mid X$ and every prime of $D$ divides $b$.
[The divisibility argument](../three/Three/BeneluxTenDivisor.lean)
gives

$$
Z^2\mid N,\qquad Z^8<N^3,\qquad V^2\mid N^9,\qquad V\nmid N^4.
$$

For example, $Z^8\mid N^4$ and $R\mid N^4$ with $\gcd(Z,R)=1$.
Thus $Z^8 R\le N^4$ and $R>N$ gives the strict inequality.

Take the prime $p$ supplied by [the strict bound at 29/3](Boundary.lean).
With $e=v_p(X)$ and $f=v_p(V)$, we have $26e<3f$ and $f<9e$.
Hence $e\ge4$, $f\ge35$ and $f\ge8e+3$. Since $V\mid DX^8$,
we obtain $p^3\mid D$ and $p\mid b$.

### Bounding the two quotients

The [spectral estimates](FineTen.lean) give $X<2^{44}$ and
$s^3<2^{64}X$, so $Z^8<2^{108}$. The first
[finite check](../three/Three/BeneluxTenRows.lean) uses the looser
bound $Z\le23171$. It considers $b\ge2$, $b\mid D$, $D\mid b^{14}$
and $p^3\mid D$ for some prime $p\mid b$. The power 14 suffices
because $D<2^{15}$ and every prime of $D$ divides $b$.

Write $u=a+\delta^3D$, $R=ha+\delta^4D=\delta u+Na$ and $RA=u^4$.
Put $m=aZ^2$. Then $R\equiv\delta u\pmod m$. Cancelling $u$, which
is coprime to $m$, gives

$$
\delta A\equiv u^3\pmod m,\qquad (\delta A)m\le\delta u^4.
$$

[Checking these candidates](../three/Three/BeneluxTenWidth.lean)
rules out $a<4\delta^3D$. Thus $h\le3a^3$ and the previous descent
gives $X^{48}\le2^{80}s^{49}$. This forces $s<2^{30}$ and $Z\le2500$.
If $A<a$, then $a\le32768$ and $A$ is the least nonnegative residue
of $\delta^8D^3$ modulo $a$. The second check excludes that possibility.

Now $A\ge a$ gives $2h\le5a^2$. The
[height estimate](../three/Three/BeneluxTenHeight.lean) yields
$X^4\le16D^2h^3$. Since $D^8<h^3$, we have $X^{16}\le2^{16}h^{15}$.
The spectral estimates now give $X,s<2^{26}$.

### Three primes remain under the strict assumption

As $p^{32}\le Z^8<N^3$, only $2,3,5$ remain. At two, $\delta=1$
and the even case gives $X<2^{24}$. The
[final search](../three/Three/BeneluxTenScan.lean) runs through $X/16$
and recovers $N$ modulo $2^{35}$. At three and five, write
$N=p^8 n$ and $V=p^{35}C$. Given $n$ and $\delta$, we know $h$.
Then

$$
\delta^5C+p^5 n^5\equiv0\pmod h,\qquad 0<C\le h
$$

determines $C$. None of the candidates pass all the divisibility tests.
[Combining the exclusions](../three/Three/BeneluxTenCap.lean)
contradicts the assumption that every ratio is strictly below ten.

### What equality would require

If $Y\mid X^{10}$, [some prime attains ten](Ten.lean) and $X<2^{47}$.
At each such prime $p$, the integer $B=X^{10}/Y$ is coprime to $p$,
so $p^{v_p(X)}\mid D$. Without the strict assumption, $D^2\mid N$
and $R>N$ still give $D^8<N^3$. The [general estimate](FineGap.lean)
$s^3<2^{69}X$ gives $D^8<2^{116}$, hence
[$1<D\le23170$](TenDefect.lean). The extra factor $b$ need no longer
contain these primes. This is where the strict argument stops.

## How much of the center grows tenfold

Take all the primes whose valuations grow by a factor of at least ten.
Put

$$
S=\{p\text{ prime}\mid p\mid X,\ v_p(Y)\ge10v_p(X)\},\qquad
P=\prod_{p\in S}p^{v_p(X)},\qquad E=\frac{Y}{\gcd(Y,X^{10})}.
$$

The [product](../three/Three/BeneluxHighPart.lean) counts prime powers in
$X$. The [excess](../three/Three/BeneluxHighExcess.lean) counts the
additional powers in $Y$ beyond ten times their exponents in $X$.
Every prime of $E$ belongs to $S$. Writing $L=X/P$, we have the
[exact decomposition](../three/Three/BeneluxHighQuotient.lean)

$$
X=PL,\qquad Y=P^{10}E\,LW,\qquad
\gcd(P,LW)=\gcd(E,L)=1,\qquad W\mid L^9.
$$

For every prime of $L$, $v_p(W)<9v_p(L)$. In particular $P^{10}E$
is the entire part of $Y$ supported on $S$. The tenfold theorem gives
$P>1$. If $P$ is even then $8\mid Y$ and the
[residue calculation](../three/Three/BeneluxHighParity.lean) forces
$8\mid X$, so $8\mid P$. Thus $P\ge3$.

### The size of the product and the excess

[HighMass.lean](HighMass.lean) and [HighAverage.lean](HighAverage.lean)
give three simultaneous estimates.

$$
P^{45} E^5<2^{147}X^{13},\qquad P^5<2^{59}X,\qquad X^8<2^{1080}E^{13}.
$$

The first follows from $XP^9 E\mid Y$ and $Y^5<2^{147}X^{18}$.
The others use the gap $2(y-x)=sxX(x+2)$. In particular $P^2\mid s-2$
because $P^9\mid V=Y/X$ and $2V+s-2=sX^2$.

For the lower bound on $E$, write $s/2=h/\delta$ in lowest terms
and $N=h-\delta$ as before. Then $\delta V+N=hX^2$.
[Split the quotient](../three/Three/BeneluxHighSplit.lean) using

$$
G=\gcd(V,X^8),\qquad C=\frac{\gcd(V,X^9)}{G},\qquad V=ECG.
$$

Comparing prime valuations gives $P\mid C$, $C\mid X$ and $C^8\mid G$.
Thus $C^2\mid N$. Raising $N\equiv hX^2\pmod V$ to the fourth power
gives $G\mid N^4$. Since $hX^2\le3V$, we obtain

$$
h^2 X^4\le9E^2 C^2 G^2\le9E^2 h^9,\qquad X^4\le9E^2 s^7.
$$

The [index 50 estimate](HighLong.lean) accounts for the excess in the
spectral comparison. For $u=v_p(X)>0$, $v=v_p(Y)>0$ use
$v+9\le10u+\min(v-1,9)+v_p(E)$. Summing with weights $\log p$ gives
the following bound after the endpoint contributions are included.

$$
\log Y\le3.332993\log X+21.283+0.10166\log E.
$$

Combine this with $\log s+3\log X\le\log Y+\log2+1/200$.
Using $X^4\le9E^2s^7$ gives the lower bound on $E$.
Using $P^2\le s$ and $XP^9E\le Y$ gives the upper bound on $P$.

### A sharper estimate for smaller centers

Let $R=N^4/G$. Then $R\equiv\delta^4 EC\pmod h$ since $V\equiv1\pmod h$.
Equality would imply $V\mid N^4$, hence $V\mid X^8$ by coprimality
with $h$. This contradicts the ninth-power exclusion. The
[two possible signs](../three/Three/BeneluxHighSigns.lean) yield

$$
X<2^{47}E^2\quad\text{or}\quad
\bigl(X^5<2^{70}E^{16}\ \text{and}\ P^8<8X^2\bigr).
$$

* If $R>\delta^4 EC$, then $R>h$, so $G<h^3$. From $C^8\mid G$
  we get $V^8\le E^8h^{27}$. This yields $X^{73}<2^{37}Y^{19}E^8$.
  The [index 16 comparison](HighCost.lean) gives the first alternative.
* Otherwise write $\delta^4 EC=R+kh$ and $N=C^2n$, with $k,n>0$.
  Now $R\le n^4$, $C\mid R+\delta k$ and $kCn\le16E$. Also
  $X^2R\le3EC h^3$ and $h\le2C^2n$. If $C\le2R$ then
  $C^5\le2(Cn)^4$ and $X^2\le6E h^3$. Otherwise $C\le4k$
  and $h\le128E$. [Both cases](HighCost.lean) give the second size
  bound. Finally $P^8\le G<\delta^3 X^2$ since $\delta^4 EC>h$.

### A small product forces a large ratio

For integers $a\ge0$, $b>0$, a maximum ratio at most $10+a/b$
is equivalent to $Y^b\mid X^{10b+a}$, hence to $E^b\mid P^a$.
[Consequently](HighMass.lean)

$$
X^{8b}<2^{1080b}P^{13a}.
$$

The two alternatives above give $E^4>X$ for $X\ge2^{94}$.
The unconditional bound on $E^{13}$ gives $E^2>X$ for $X\ge2^{720}$.
For any nonnegative integer $t$, [HighTrade.lean](HighTrade.lean)
therefore forces a ratio greater than $10+t$ at a prime of $P$ if
either row of the following table applies.

| Center size | Size of the selected part |
| ---: | ---: |
| $X\ge2^{94}$ | $P^{4t}\le X$ |
| $X\ge2^{720}$ | $P^{2t}\le X$ |

For example, at $X\ge2^{720}$, either $P>X^{1/20}$ or some ratio
exceeds twenty. The proof leaves open whether a single small prime
can account for most of the excess.

The weighted average of $v_p(Y)/v_p(X)$ on $S$, with weights
$v_p(X)\log p$, equals $10+\log E/\log P$. Keeping the unrounded
logarithmic bounds gives [three inequalities](HighAverage.lean)
for this average.

| $X$ at least | Proven inequality | Weighted average |
| ---: | ---: | ---: |
| $2^{227}$ | $P<E$ | $>11$ |
| $2^{484}$ | $P^2<E$ | $>12$ |
| $2^{5324}$ | $P^3<E$ | $>13$ |

### Excess above the thirteenth power

For any integer $B>0$ with $Y\mid B X^{13}$, the
[thirteenth-power estimate](ThirteenJump.lean) gives

$$
X^8<2^{2280}B^{25}.
$$

Taking $B=1$ proves that some ratio exceeds thirteen for $X\ge2^{285}$.
Taking $B=Y/\gcd(Y,X^{13})$ bounds the size of the excess above thirteen.
For a given prime $p$, put $F=E/p^{v_p(E)}$. If $v_p(Y)\le13v_p(X)$,
then $p^{v_p(E)}\mid X^3$, so $Y\mid F X^{13}$. Thus
$X^8\ge2^{2280}F^{25}$ forces the ratio at $p$ itself above thirteen.

Here is the [arithmetic argument](ThirteenExcess.lean). Set $t=s-2$.
From $V\mid B X^{12}$ and $t\equiv s X^2\pmod V$ we get an integer
$R=B t^6/V$. Since $2V\equiv2\pmod s$ and $t\equiv-2\pmod s$,

$$
2R\equiv128B\pmod s.
$$

Equality would give $64 V=t^6$, excluded by the
[consecutive squares argument](../three/Three/BeneluxFourteenZero.lean).
Consequently $s\le128B$ or $s\le2R$. In the first case,
$sX^2\le3V\le3B s^6$ gives $X^2\le2^{37}B^6$. In the second,
$s^2 X^2\le6VR\le6B s^6$, so $X^2\le6B s^4$.

At $X\ge2^{25}$ the [nine-layer estimate](ExcessCost.lean) gives

$$
8104021345108\log s \le
2707421172194\log X +820410560028\log E+160760000000000.
$$

The cap implies $E\mid P^3 B$. Cubing this divisibility and using
$P^9E\mid V$ gives $E^4\le sX^2 B^3$. Substitute this in the
logarithmic estimate and use $X^2\le6B s^4$ in the second case.
Both cases give the claimed bound, which is immediate below $2^{25}$.

### Keeping the repeated prime factors of X

For $X\ge2^{25}$, [RadicalWeighted.lean](RadicalWeighted.lean) gives

$$
X^{83}<2^{9038}E^{125}P^{33},\qquad
s^{39}X^{11}<2^{3608}E^{39}P^{13}.
$$

In the preceding logarithmic estimate one can
[add to the left side](RadicalCost.lean) the nonnegative term
$834376740208\log(X/\operatorname{rad} X)$.
For $u=v_p(X)>0$ and $w=v_p(V)$ we have
$v_p(s-2)\ge\min(w,2u)$. Below the tenfold threshold $w\le9u-1$.
At or above it $v_p(P)=u$ and $v_p(E)=w-9u$. In either case

$$
v_p(Y)+1\le v_p(E)+v_p(P)+2u+4v_p(s-2).
$$

[Summing over the primes of $X$](RadicalShift.lean) gives
$Y\operatorname{rad}X\le EP X^2(s-2)^4$. This bounds the extra
term from below. Combining the result with $X^4\le9E^2s^7$ gives
the two inequalities above.

## Concentration at one prime

For a prime $p\mid X$ let $D=p^{v_p(E)}$ and $F=E/D$. Thus $F=1$
means that no prime other than $p$ has valuation ratio greater than ten.
The distinction between $E$ and $V=Y/X$ matters here. Even when $F=1$,
many primes may divide $V$.

### Forcing another prime

Suppose $a,b,r$ are nonnegative integers, $b>0$, and

$$
A=\max(a,b),\qquad A^{20}\le X,\qquad X^3\le(p^r)^4,\qquad
(bX)^2\equiv a^2\pmod{p^r}.
$$

[ConcentrationFar.lean](ConcentrationFar.lean) proves

$$
X<2^{820}F^9.
$$

In particular $X\ge2^{820}$ forces [a prime $q\ne p$](ConcentrationAway.lean)
with $q\mid X$ and $v_q(Y)>10v_q(X)$. This applies to both $X=p^r+p$
and $X=p^r-p$ for $r\ge21$, using $a=p$ and $b=1$. It does not exclude
concentration at a different prime.

Here is the obstruction. Suppose $X\ge2^{820}F^9$. The lower bound on
$E$ forces $D>1$, hence $p^9D\mid V$. The
[height estimates](ConcentrationRange.lean) give

$$
s\le 2^{31}X^{0.596992},\qquad s\le 2^{32}X^{0.332993}E^{0.10166}.
$$

The first gives $sA^2<p^r$. The equation $2V+s-2=sX^2$ implies

$$
s a^2\equiv(s-2)b^2\pmod{\min(p^9D,p^r)}.
$$

If the modulus exceeded $sA^2$ this would be equality. Then
$(sa/b)^2=s(s-2)$ would be an integer square strictly between
$(s-2)^2$ and $(s-1)^2$. The
[arithmetic lemma](../three/Three/BeneluxConcentrationFar.lean)
therefore gives $2^9D\le sA^2$. Substituting $D=E/F$ and the second
height estimate yields $E^{0.89834}\le2^{23}X^{0.432993}F$.
Together with $X^8<2^{1080}E^{13}$ this contradicts $X\ge2^{820}F^9$.

### Sums and differences of powers

Let $X=p^aL$ with $a\ge1$ and $L=p^k+1$ or $L=p^k-1$.
[ConcentrationPowers.lean](ConcentrationPowers.lean) proves

$$
X<2^{454}F^5.
$$

For $X\ge2^{454}$ this forces a prime $q\ne p$ of $L$ with
$v_q(Y)>10v_q(X)$. The full $q$-power in $X$ must satisfy
$(q^{v_q(X)})^5<2^{59}X$. If $q=2$ then $8\mid X$.

When $p^k\pm1$ is a prime power and $a,k$ are positive, the
[two-prime argument below](#excluding-adjacent-prime-powers)
rules out the match at every size.

To prove the bound for sums and differences, suppose $X\ge2^{454}F^5$.
The [height estimates above](ConcentrationScaled.lean) now give
$D>1$, $s<2^7 D$ and $s^3<X^2$. The full power of $p$ in $V$
is $p^{9v_p(X)}D$. Thus the same nonsquare argument gives a
contradiction for any $u,v,r$ with $v>0$, $A=\max(u,v)$ and

$$
(vX)^2\equiv u^2\pmod{p^r},\qquad
2^7 A^2\le p^{9v_p(X)},\qquad X^2 A^6\le(p^r)^3.
$$

Both $p^{9v_p(X)}D$ and $p^r$ then exceed $sA^2$.
Take $u=p^a$, $v=1$, $r=2a+k$. We have $L^2\equiv1\pmod{p^k}$.
Since $D>1$, the power $p^a$ divides $P$, so $(p^a)^5<2^{59}X$.
Combining this with $X\le 2p^ap^k$ and $X\ge2^{454}$ gives
$X^2\le(p^k)^3$, as required.

### Near multiples with a general cofactor

Write $X=p^eL$ with $e\ge1$. The cofactor $L$ may have several prime
divisors and may even contain further powers of $p$. If $L=t p^k\pm c$
for integers $t,k\ge0$ and $c\ge1$, the [two alternatives](ExcessNear.lean)
are

$$
X<2^{392}(c^2F)^5\qquad\text{or}\qquad
X^2<2^{158}((t+1)c^2)^5.
$$

For $t<2^{125}$ the first bound always holds, since the second gives
$X^2<2^{783}c^{10}$ and $F\ge1$. In particular, for $c=1$ and
$X\ge2^{392}$ there must be some $q\ne p$ with $v_q(Y)>10v_q(X)$.
This improves the preceding cutoff for $t=1$.

To prove this, retain [nine repeated layers and the endpoint costs](ExcessCost.lean)
in the spectral comparison. Combining with $X^4\le9E^2s^7$ gives
[the estimate](ExcessRatio.lean)

$$
X\ge2^{25}\ \Longrightarrow\ s^{106}X^{23}<2^{10192}E^{106}.
$$

Suppose $0<b\le(p^e)^2$, $-A<a\le A$ and
$bL^2\equiv a\pmod{p^k}$. The [short residue bound](ExcessShort.lean) is

$$
X\ge2^{392}(AF)^5\ \Longrightarrow\
p^k<sA,\qquad (sp^e)^5<2^{158}X^3.
$$

Indeed, the lower bound on $E$ forces $D>1$. The estimate above
gives $sA<3^7D$ since $2^{10192}\le(3^7)^{106}(2^{392})^{23}$.
For $u=v_p(X)$ we have $p^u\ge3$, including when $p=2$ since then
$8\mid X$. The full power of $p$ in $V$ is $p^{9u}D$. The
[signed residue estimate](../three/Three/BeneluxConcentrationCofactor.lean)
therefore gives $\min(p^k,p^{7u}D)<sA$, forcing $p^k<sA$.
Also $p^e\mid P$, so the [joint bound](MultiplierNinth.lean) applies.
Now take $b=1$ and $a=A=c^2$. If the first alternative fails,
$L\le t p^k+c\le(t+1)sc^2$. Multiply by $p^e$ and use the joint
bound to get the second alternative.

### Strict growth away from one prime

**For $X=p^e(t p^k\pm1)$ with $e\ge1$, $t<2^{55}$ and $X\ge2^{217}$,
there is a prime $q\ne p$ with $v_q(Y)>10v_q(X)$.**
For $X\ge2^{235}$ the stronger conclusion $F\ge52$ holds.
The [near-multiple theorem](StrictNear.lean) allows composite cofactors
and also gives a bound with variable $c$.

$$
L=t p^k\pm c,\qquad c\ge1,\qquad c^2 F\le51
\quad\Longrightarrow\quad
X<2^{217}(c^2F)^3\quad\text{or}\quad X^2<2^{158}((t+1)c^2)^5.
$$

For $t<2^{55}$ the second alternative implies the first.
For $c=1$ the first alternative contradicts $F=1$ once $X\ge2^{217}$.
It contradicts $F\le51$ once $X\ge2^{235}$ since $51^3<2^{18}$.

The new ingredient is a [dichotomy](SharedDichotomy.lean).

$$
X\ge2^{49}\quad\Longrightarrow\quad
3s\le128E\quad\text{or}\quad X^2\le E s^3.
$$

Return to $V=ECG$, $N=h-\delta=C^2n$ and $RG=N^4$. For any
$g\mid\gcd(E,P)$, [SharedExcess.lean](SharedExcess.lean) proves
$sg\le128E$ or $X^2g\le3Es^3$. To see this, suppose $sg>128E$.
Then $hg>4\delta^5E$ for either parity of $s$.
If $R\ge\delta^4 EC$ we already have $R\ge Cg$.
Otherwise $\delta^4EC=R+kh$ gives

$$
R+\delta k=\delta^4EC-k C^2n,\qquad Cg\mid R+\delta k.
$$

Here $g\mid C$ because $P\mid C$. Also $4\delta k<Cg$ by the lower
bound on $hg$. Hence $3Cg\le4R$. Using $4hX^2\le9V$ and $RG=N^4$
gives $X^2g\le3E h^3$. At $X\ge2^{49}$ the earlier size alternatives
force $E>2$. Every prime of $E$ divides $P$, and even $P$ is divisible
by eight, so $\gcd(E,P)\ge3$.

Now use the same signed residue $bL^2\equiv a\pmod{p^k}$ as above.
[StrictShort.lean](StrictShort.lean) proves

$$
AF\le51,\quad X\ge2^{217}(AF)^3
\quad\Longrightarrow\quad sAF<3^7 E,\qquad p^k<sA.
$$

Indeed, $128\cdot51<3^8$ handles $3s\le128E$. For the other case
substitute $X^2\le E s^3$ into the nine-layer estimate. In both cases
$sA<3^7 D$ and the signed residue argument applies.

### A bound depending on the other tenfold primes

Write $T=P/p^{v_p(P)}$. Keeping $P$ in the estimates gives a second
[short residue test](RadicalShort.lean). For the same $a,b,A$,

$$
2^{1455}(AF)^{18}T^6\le X^5\quad\Longrightarrow\quad p^k<sA.
$$

Thus for $L=t p^k\pm c$, $c\ge1$ and $t<2^{84}$,
[RadicalNear.lean](RadicalNear.lean) gives
$X^5<2^{1455}(c^2 F)^{18}T^6$. For $c=1$ this forces a second
prime reaching **at least** tenfold growth when $X\ge2^{291}$.
A prime whose ratio is exactly ten contributes to $T$ but contributes
nothing to $F$. The distinction matters when $2^{55}\le t<2^{84}$.

### Signed residues at several primes

Take any $R\mid P$ and write $X=R L_R$. Let $M,A,b$ be positive
integers and $a$ a signed integer such that

$$
b\le R^2,\qquad -A<a\le A,\qquad bL_R^2\equiv a\pmod M.
$$

For $G=\gcd(R^7 E,M)$ the [joint estimate](ConcentrationJoint.lean) is

$$
G^{32}X^7<2^{3413}(AE)^{32},\qquad
X\ge2^{454}\ \Longrightarrow\ G<128AE.
$$

Indeed $R^2G\mid V$. After multiplying the gap equation by $b$ we
obtain $sR^2a\equiv(s-2)b\pmod{R^2G}$. The right side lies strictly
between zero and $sR^2$. The [signed interval](../three/Three/BeneluxConcentrationCofactor.lean)
therefore makes equality impossible and gives $G<sA$. The estimates
on $s$ and $E$ above imply $s^{32}X^7<2^{3413}E^{32}$ and, for
$X\ge2^{454}$, $s<128E$.

For $X=p^eL$, $b\le(p^e)^2$, $-A<a\le A$ and
$bL^2\equiv a\pmod{p^k}$, the [single-prime version](ConcentrationSigned.lean)
gives $X<2^{454}F^5$ whenever $128A\le(p^e)^7$ and
$X^2A^3\le(p^k)^3$. The numerator $a$ may be negative or a nonsquare.

The [quadratic calculation](../three/Three/BeneluxConcentrationPolynomial.lean)
also covers a polynomial $uX^2+vX+w$ divisible by $M\mid V$ with
$v\ne0$. Eliminate $X^2$ and square to obtain

$$
M\le\left|(s(u+w)-2u)^2-s(s-2)v^2\right|.
$$

For either endpoint quotient $T=y/x$ or $T=(y+2)/(x+2)$,
[the endpoint form](../three/Three/BeneluxConcentrationEndpoint.lean)
gives $M\le |sb(b-2a)+2a^2|$ if $bT\equiv a\pmod M$ and $b\ne0$.
In particular, if $X\ge2^{454}$ then every signed representative
$a$ of $T$ modulo $P^9E$ satisfies $P^{11}<512a^2$.

### Counting pairs

For $2^n\le X<2^{n+1}$, the [bounds](ConcentrationCount.lean) apply
to any finite set of distinct pairs $(x,y)$ satisfying the three support
equalities and the three divisibilities. The prime may vary with the pair.

| Condition for some prime $p$ | Upper bound on the number of pairs |
| --- | ---: |
| $F\le2^f$ with $f$ a nonnegative integer | $2^{\lfloor79n/100\rfloor+f+123}$ |
| $E^2\le D^3$ | $2^{\lfloor99n/100\rfloor+123}$ |

The first row includes $F=1$ by taking $f=0$. For $E>1$ the second
asks that $p$ account for at least two thirds of $\log E$.
These bounds grow more slowly than $2^n$ for fixed $f$, but they
still permit exceptional pairs.

For the count, choose a prime of $P$ satisfying the condition. If a
witness does not divide $E$, any prime of $P$ works. Then $s=2+p^2z$
with $z>0$. For $s\le H$, the integers $\lfloor H/p\rfloor+z-1$
lie in [disjoint intervals](../three/Three/BeneluxConcentrationCount.lean)
for distinct primes, so there are at most $H$ choices of $(p,s)$.
For fixed $(p,s)$ and $D_1,D_2>1$, the
[spacing lemma](../three/Three/BeneluxConcentrationSpacing.lean) gives

$$
X_1\equiv\pm X_2\pmod{p^7\min(D_1,D_2)}.
$$

Consequently, if $D\ge M$, at most two centers occur per interval of
$M$ consecutive integers for fixed $(p,s)$. The gap determines $y$
once $X$ and $s$ are known.

Let $m$ be the exponent in the appropriate row minus $123$. Take the
first of $\lfloor 2n/5\rfloor,\lfloor107n/250\rfloor,\lfloor3n/5\rfloor$
for which $s\le2^{34+r}$, calling that integer $r$.
The [height argument](ConcentrationRange.lean) guarantees such a choice
and gives $D\ge2^{\max(0,n+r-m-85)}$. Using this lower bound as $M$
and $2^{34+r}$ as $H$ gives [at most $2^{m+121}$ pairs per range](../three/Three/BeneluxConcentrationBand.lean).

### Recovering the larger partner

Fix $X$, a prime $p\mid X$ with $v_p(Y)\ge10v_p(X)$, and a bound
$F\le2^f$. Put $B=p^{9v_p(X)}$. The
[candidate theorem](ConcentrationCandidates.lean) gives the following
limits for this choice of $X,p,f$.

| Sufficient condition | Number of possible $Y$ |
| --- | ---: |
| $X\ge2^{490+5f}$ or $B\ge2^{56+f}$ | At most two |
| $X\ge2^{5720+55f}$ or $B\ge2^{110+f}$ | At most one |

For $F=1$, taking $p^{v_p(X)}\ge128$ suffices for the first row,
and $p^{v_p(X)}\ge8192$ suffices for the second, at any height.

To compute the candidates, let $i$ be the least nonnegative $k$ for
which $C=2^fp^k$ satisfies

$$
X^8<2^{1080}C^{13},\qquad X<2^{47}C^2\ \text{or}\ X^5<2^{70}C^{16}.
$$

Let $j$ be the least nonnegative $k$ with $2^{155}X^3<(Bp^k)^5$.
For $k=i,j$ set $h=9v_p(X)+k$. Take the least nonnegative residue

$$
s_k=2\sum_{\ell=0}^{h-1}X^{2\ell}\bmod p^h,\qquad
Y_k=X+\left\lfloor xX(x+2)s_k/2\right\rfloor.
$$

Only $Y_i$ needs testing under the stronger size condition.
Indeed $BD\mid V$, so $s(1-X^2)\equiv2\pmod{p^h}$ for each
$k\le v_p(E)$. The [geometric sum](../three/Three/BeneluxConcentrationResidue.lean)
recovers $s$ as soon as $s<p^h$. The
[size estimates](ConcentrationHeights.lean) ensure this for a usable
index among $i,j$.

### Uniqueness from a shared divisor

There are [stronger uniqueness tests](SharedUnique.lean) that do not
require computing candidates. Fix $X$ and a prime $p\mid X$, and
restrict attention to partners where $p$ reaches at least tenfold growth.
Put $H=p^{v_p(X)}$, $T=P/H$, $F=E/p^{v_p(E)}$. Among partners satisfying
at least one of the following conditions, there is at most one.

$$
2^{100}F\le H^{10},\qquad
2^{5338}F^{54}\le X,\qquad
2^{1320}F^{15}T^4\le X.
$$

When $F=1$, this gives uniqueness for $H\ge1024$ at any height, or
for $X\ge2^{5338}$ at any $H$. If also $T=1$, $X\ge2^{1320}$ suffices.

Here is the argument for two partners with quotients $V_1,V_2$ and
multipliers $s_1,s_2$. The two identities $2V_i=2+s_i(X^2-1)$ give

$$
s_1+V_1s_2=s_2+V_2s_1.
$$

In fact we can take $H\ge3$ dividing both $P_i$, and $D$ dividing
both $E_i$. Use $F=E_1/D$ and $T=P_1/H$. Then $H^9D$ divides both
quotients. The [size estimates](SharedSize.lean) and
[comparison](SharedCompare.lean) give $s_i<H^9 D$ for $i=1,2$ if
any of the three tests holds for the first partner.
Thus $s_1=s_2$, which determines the partner.
In the single-prime application label the partners so that
$v_p(E_1)\le v_p(E_2)$, and take $D=p^{v_p(E_1)}$.

### Restrictions on the whole quotient

Assume now that $V=p^{q^a}$ with $p,q$ prime and $q$ odd.
[Multiplicative orders at both endpoints](../three/Three/BeneluxConcentratedOrder.lean)
give $p>5$, and odd $X$ forces $p\equiv1\pmod8$.
If $p<q$ then [the descent on endpoint factors](../three/Three/BeneluxConcentratedOrderSplit.lean)
gives $p\ge31$. If $p=2^j+1$ then
[the predecessor argument](../three/Three/BeneluxConcentratedOrderPower.lean)
forces $q=3$, $3\mid X$ and $x\equiv2\pmod4$.

For $V=2^{m q^a}$ with $q$ an odd prime, either $m=2$ and $q=3$,
or [$2^m-1$ has at least two distinct prime factors](../three/Three/BeneluxConcentratedOrderMersenne.lean).

### Proper divisors and signed periods

Assume $X\ge2^{80}$ and put $M=\operatorname{lcm}(x,x+2)$.
[OrbitDivisors.lean](OrbitDivisors.lean) proves

$$
u\mid V,\qquad v\mid V,\qquad 0<u<v<V
\quad\Longrightarrow\quad u\not\equiv \pm v\pmod M.
$$

Indeed $V\equiv1\pmod M$, $V\le1+sM$ and $(2s+2)^2+1<M$.
Cancel $\gcd(u,v)$ in a putative signed congruence. The resulting
coprime divisors $A>B$ would satisfy $AB\mid V$ and $A+B\ge M$.
The [joint estimate](OrbitJointPeriod.lean) for $V=A C$, $C>1$,
gives $M\le(s+2)B+1$, hence $B>2s+2$. Then
$AB\ge B(A+B)/2>(s+1)M$, a contradiction.

As a result, if $a,b\mid V$, $a>1$, $b<V$ and
$ab\equiv\pm1\pmod M$, comparing $b$ with $V/a$ forces $ab=V$.
For a mixed quotient $V=p^j W$ with $p>1$, $j>0$, $W>1$,
$\gcd(p,W)=1$, any positive $k$ with $p^k\equiv\pm1\pmod M$ satisfies

$$
k>2j,\qquad W^{\lfloor k/j\rfloor}>X.
$$

The [first bound](OrbitDouble.lean) follows by writing $p^k$ as
a product of two divisors of $p^j$ when $k\le2j$.
For the [second](OrbitJointPeriod.lean), write $k=qj+r$ with
$0\le r<j$. Then $p^r\equiv\pm W^q\pmod M$.
The joint estimate yields $X^2\le2(s+2)W^q+3$.
The [corresponding estimate at either endpoint](OrbitLong.lean)
is $x+i<5s W^{2q}$ for a signed period modulo $x+i$, $i=0,2$.
Also $j$ is the [first exponent](OrbitSignedFactor.lean) for which
$p^j W\equiv\pm1$ at that endpoint.

### Counting partners at a fixed center

If $X\ge2^{80}$ and $X$ has at most three distinct primes,
[OrbitPacking.lean](OrbitPacking.lean) bounds the number of larger
partners by the number of these primes. Put $G=\gcd(V,X^2)$.
Then $G\mid s-2$ and $V/G>X^2/2$. The integers $V/G$ and $X^2/G$
are coprime, and $X^2/G>1$. Thus $V/G$ is supported on at most
two primes. Some prime power in it exceeds $X/2$.
Two partners using the same prime would share a divisor above
$X/2$ in their quotients. The multiplier identity above then
forces equality since $7s_i<2X$ for each partner.

## Prime-power quotients

**Suppose $V=Y/X=p^j$ for a prime $p$. Then some prime $r\ne p$
has $v_r(X)=v_r(Y)=1$.** There is no lower bound on $X$ in
[the theorem](PrimeQuotient.lean) and $X$ may have any number of
prime divisors. In particular, if $X=p^e L^m$ then $m=1$, including
when $L$ is composite. This concerns the entire quotient $V$.
Concentration of the excess $E$ at $p$ alone still allows other
primes to divide $V$.

### Lower bounds on the multiplier

The tenfold jump must occur at $p$, so $j\ge9$ and $p^2\mid s-2$.
If $p=2$, then $8\mid X$ and $128\mid s-2$ by $sX^2=2p^j+s-2$.
[The multiplier estimates](PrimeGapReduce.lean) are

$$
X<2^{200}\ \Longrightarrow\ s\ge2^{23},\qquad
X<2^{307}\ \Longrightarrow\ s\ge2^{18}.
$$

For the first estimate suppose $s<2^{23}$. Then $p<2900$ and
$2^{28}\le p^j<2^{423}$ since $X>1000$ and $s\ge1155$.
For each $p$ and eligible $s$, the [test](SmallGapScan.lean)
uses $s\mid 2(p^j-1)$. If $s$ fails to divide the product of these
numerators over an interval of exponents, it discards the whole interval.
For a single exponent it checks whether

$$
1+\frac{2(p^j-1)}s=X^2
$$

can be a square above $1000^2$. It discards $p^j=X^4$, since
$Y=X^5$ contradicts the tenfold jump. Lean checks the
[stopping bounds and residue filters](SmallGapSound.lean)
and [every block of the calculation](SmallGapCheck.lean).
The [interval lemma](SmallGapBlock.lean) combines the results for
adjacent intervals using just their start and length. The 274 blocks
for bases up to 47 compile in 18 separate files to limit peak memory.
Above 47 the check includes every integer base through 2899, which
avoids a primality test inside the calculation.

For $2^{200}\le X<2^{307}$ and $s<2^{18}$ we have
$p<512$ and $2^{400}\le p^j<2^{640}$. The
[earlier test](RepeatedCofactorScan.lean) covers this range.
Lean checks [its coverage](RepeatedCofactorSound.lean) and
[its computation](RepeatedCofactorCheck.lean) separately.

### Finding a prime that occurs once

We first prove $y\ge3\cdot2^{72}$ and $y\ge5^{11}(x+2)$.
For $X\ge2^{25}$ these follow from the gap equation. Below this
cutoff $s\ge2^{23}$ gives the second inequality. If the first fails,
$Y\le3\cdot2^{72}$, so $p^j<2^{64}$, $p<140$ and

$$
X\le\min\left(\sqrt{1+p^j/2^{22}},\frac{3\cdot2^{72}}{p^j}\right).
$$

A [second search](ShortCenterScan.lean) checks multiples of $p$
up to this bound, using multiples of eight for $p=2$. It tests
$X^2-1\mid2(p^j-1)$ and excludes $p^j\mid X^8$.
[The coverage proof](ShortCenterSound.lean) and
[the kernel calculation](ShortCenterCheck.lean) leave $X=4304$,
which fails the [right endpoint test](DistanceException.lean).

Now assume there is no prime $r\ne p$ occurring once in both centers.
Every prime occurring once in $X$ would have to be $p$ and hence
occur at least ten times in $Y$. If $X<2^{200}$, the
[index 32 estimate](RepeatedCofactorSmall.lean) gives $s<2^{23}$.
For $X\ge2^{200}$, the [index 50 estimate](RepeatedCofactor.lean)
gives both $X<2^{307}$ and $s<2^{18}$. Each case contradicts one
of the multiplier estimates. [PrimeNeutral.lean](PrimeNeutral.lean)
combines the two arguments.

## Unchanged primes for general quotients

Write $S$ for the product of primes with $v_r(Y)=1$.
Let $L_{12}$ and $L_{22}$ be the products of primes with
$(v_r(X),v_r(Y))=(1,2)$ and $(2,2)$ respectively.
The [valuation estimates](MixedValuations.lean) and
[endpoint estimates](MixedEnds.lean) give the following bounds.

| Quantity | Verified bound |
| --- | --- |
| $X$ | [$X<2^{327}S^{10}$](MixedThreshold.lean) |
| $X$ | [$X<2^{311}(S^2 L_{12})^5$](MixedBounds.lean) |
| $X$ | [$X<2^{70}(S^2 L_{22})^2$ and $X<2^{58}(S^2 L_{22} L_{12})^2$](MixedBounds.lean) |
| $P$ | [$P^7<1155^7 S^2$ and $P^4<2^{53}S$](MixedHigh.lean) |

Thus $X\ge2^{70}$ forces a prime whose exponent stays equal to
one or two. At $X\ge2^{327}$ a prime of exponent one in both centers
is compulsory. A key divisibility is $P^2 L_{12}\mid s-2$.
Every prime of $L_{12}$ occurs exactly once in $V$.

More specifically, if $V=p^j W$ with $p$ prime and $j\ge2$, let $U$
be the product of primes occurring exactly once in $W$. Then
$L_{12}\mid U$. At $X\ge2^{311}U^5$ some prime occurs
[exactly once in both centers](MixedNeutral.lean).
If $S=1$ and $X\ge2^{25}$, the
[cofactor estimate](MixedCofactor.lean) gives

$$
X^5<2^{1553}L_{12}^{23},\qquad s^5<2^{122} L_{12}^2,\qquad
s<2^{38},\qquad P<1155.
$$

For $S=1$ and $X\ge2^{311}$ an [odd prime](MixedWitness.lean)
$r\ne p$ must have $(v_r(X),v_r(Y),v_r(W))=(1,2,1)$.

## Centers with two prime divisors

Let $S$ be the product of primes occurring exactly once in $Y$.
Each has exponent one in $X$ as well. The [first repeated layer](ConcentratedSupport.lean)
in the spectral comparison yields [the estimates](ConcentratedSupportBound.lean)

$$
0.10986\log X+0.8085\log s<\log S+47.193\log2,\qquad X<2^{355}S^{10}.
$$

For a prime occurring once in $X$, either it contributes to $S$ or
it divides $V$ and hence $s-2$. This gives
$\operatorname{rad}(X)^2\le X S s$. If no prime goes from exponent
one to two, all those missing from $S$ contribute their squares to
$s-2$. The [improved bound](ConcentratedSupportPower.lean) is then
$X<2^{324}S^{10}$. This improvement also holds when $V$ is a prime power.

### Primes missing from the quotient

Let $B$ be any positive integer divisible by every prime of $X$
that is absent from $V$. We have $S\le B$. Each prime shared by $X$
and $V$ divides $s-2$ by $2V+s-2=sX^2$, so
$\operatorname{rad}(X)\le(s-2)B$. Keeping both bounds in the
[spectral comparison](Neutral.lean) gives

$$
X^8<2^{464}B^{17}.
$$

In particular $X\ge2^{58}$ forces at least one prime of $X$ to be
absent from $V$. Suppose $X=p^e q^m$ with $p,q$ distinct primes and
$e,m>0$. Label the prime powers so that $p^e\le q^m$. The tenfold
jump cannot be at $q$, since $(q^m)^5<2^{59}X$ and $X\le(q^m)^2$
would give $X^3<2^{118}$. Thus $p$ divides $V$ and $q$ does not.
[The resulting bounds](TwoPure.lean) are

$$
V=p^j,\qquad X^8<2^{464}q^{17}.
$$

**There is at most one larger partner for this $X$.** In fact,
[at any $X\ge2^{23}$](TwoUnique.lean), let $V,W$ be the center quotients
of two matches with multipliers $s,t$. The gap equations give
$s+Vt=t+Ws$. If $V\mid W$ then $s\equiv t\bmod V$. Both multipliers
are smaller than $V$, since their fifth powers are less than
$2^{155}X^3$ and $V\ge X^2$. Thus $s=t$. Powers of the same prime are
always comparable by divisibility.

For $X\ge2^{61}$ we also have [$2p^e<q$](TwoSeparation.lean).
Otherwise $m=1$ would give $X\le2(p^e)^2$, contradicting the size
bound on $p^e$. When $m\ge2$ we have $S=1$ and
$\operatorname{rad}(X)\le2(p^e)^2\le2s$. Applying the same spectral
estimate with these bounds would give $X^8<2^{481}$.

### How often the larger prime can occur

If $X=p^e q^m\ge2^{54}$ and $p$ has ratio at least ten,
[then $m\le2$](RepeatedCofactorCube.lean). Here even a composite
base $q$ is allowed. Otherwise each prime with exponent at most two
in $X$ would have to be $p$, so it would have exponent at least six
in $Y$. The spectral estimate with five repeated layers then gives
$X<2^{54}$.

**If $X=p^e q^m\ge2^{40}$ with $p<q$ prime and $e,m>0$, then**

$$
m=1,\qquad p^e<q,\qquad X^4<2^{59}q^5,\qquad q>2^{20},\qquad V=p^j.
$$

In particular there is [at most one larger partner](PrimeQuotient.lean)
from $2^{40}$ onward, by the divisibility argument above.

To see this, suppose first that every prime of $X$ divides $V$.
Each then divides $s-2$. Since $P^2\mid s-2$, each also divides
$(s-2)/P$. Thus $3\operatorname{rad}(X)\le P\operatorname{rad}(X)\le s-2$.
If every prime in $Y$ had exponent at least three, we could retain
two repeated copies of each in the spectral comparison. The
[resulting bound](SharedSupport.lean) would be $X<2^{40}$.

Label the prime with the tenfold jump temporarily by $p$.
If the other prime $q$ were repeated in $X$, there are two cases.

* If $q\mid V$, both primes divide $V$ and reach exponent three
  in $Y$, which was just excluded.
* Otherwise $V$ is a power of $p$, and the
  [prime occurring once](#prime-power-quotients) must be $q$.

Thus the other prime occurs once. Its value exceeds the entire power
of the jumping prime, since $(p^e)^5<2^{59}X$ and $p^e\ge q$ would
give $X^3<2^{118}$. This proves that $p$ is the smaller prime.
Multiplying the fifth-power bound by $q^5$ gives
[the stated bound on $q$](PrimeCofactor.lean).

Finally, if $q\mid V$ then every prime in $Y$ is repeated. Retaining
one repeated copy gives [$s<3X$](RepeatedGap.lean). But $q>P$,
$q\mid s-2$ and $P^2\mid s-2$, so $3X\le P^2q\le s-2$.
This [last contradiction](PrimePure.lean) leaves $V=p^j$.
In particular the earlier [square case](RepeatedCofactorWindow.lean)
between $2^{58}$ and $2^{200}$ is excluded.

### Orders and the size of the remaining prime

For any number of center primes, $P^9 E\mid V$. Using this in the
[gap estimate](JointMultiplier.lean) gives $(sP)^5<2^{176}X^3$.
Keeping [nine repeated layers](ConcentratedSupportCut.lean) in the
spectral comparison gives the [sharper estimates](MultiplierNinth.lean)

$$
X\ge2^{61}\ \Longrightarrow\ (sP)^5<2^{158}X^3,\qquad
X\ge2^{324}\ \Longrightarrow\ 2^{98}sP<X.
$$

Suppose the quotient at position $i$ is $w^j$. For an adjacent
position $k$ write $x+k=NB$. If $X\ge2^{79}B^5$, or if
$X\ge2^{211}$ and $B\le P$, [the order theorem](OrbitOrders.lean) gives

$$
\operatorname{ord}_N(w)=j,\qquad w^d\not\equiv-1\pmod N\ (d\ge0),
\qquad 2j\mid\varphi(N).
$$

Indeed the quotient is one modulo $N$. If a proper root $z$ is
also one modulo $N$, write $z=1+Nu$ and $w^j=z^h$ with $h\ge2$.
Let $b$ be the third entry. Expanding the gap equation
$2z^h=2+sNBb$ modulo $N^2$ gives $2hu\equiv sBb\bmod N$.
The [spacing lemma](PowerSpacing.lean) gives $2hu<sB$. Since
$b=NB\pm1$ or $NB\pm2$, this is impossible for $N\ge3sB$.
If any power represents $-1$ it must be the halfway power $z$.
Writing $z+1=Nu$ then gives $4u+sBb\equiv0\bmod N$, again impossible
since $4u<sB$. Thus [the subgroup generated by $w$](OrbitSign.lean)
has even index.

For $X\ge2^{122}$ these conclusions hold with the [reduced modulus](OrbitSupport.lean)

$$
M(n)=\gcd(n,\operatorname{lcm}(4,\operatorname{rad}(n))),\qquad n=x+k.
$$

For every prime power $\ell^a\mid j$, [some prime $r\mid n$](OrbitWitness.lean)
satisfies $\ell^a\mid r-1$. When $\ell^a>2$ we can require
[$\ell^a\mid\operatorname{ord}_r(w)$](OrbitPrimitive.lean).
In particular, if $V=w^j$ with $j=\ell^a>2$, there are two distinct
primes of order $j$, one dividing $x$ and the other dividing $x+2$.
[Their product divides](OrbitCyclotomic.lean)
$\Phi_j(w)=(w^j-1)/(w^{j/\ell}-1)$, so this value cannot be a prime power.

For $X=p^e q^m\ge2^{122}$ and $p<q$, the
[two reduced endpoint orders](OrbitRadical.lean) must agree. Either
recovers $j$ and hence $Y=Xp^j$. From $X\ge2^{200}$ the
[combined bounds](TwoStructure.lean) give

$$
X=p^e q,\quad q>2^{48}s,\quad 2j\mid\gcd(\varphi(x),\varphi(x+2)).
$$

For any positive $k$ with $p^{2k}\equiv1\bmod q$, the
[period argument](../three/Three/BeneluxConcentrationOrbit.lean)
gives $k>j$, $q\le(s-2)p^{k-j}+2$ and $2p^k>X^2q$.
In particular $p^{\gcd(\varphi(x),\varphi(x+2))}\ge X^2$.
For $X\ge2^{324}$ we also have [$q>2^{98}s$](TwoPeriods.lean).
If $8s(s-2)^2\le q(p^e)^4$, [a second application](../three/Three/BeneluxConcentrationLong.lean)
gives $20p^k>X^2 q^2$.

There is also a [rational approximation test](../three/Three/BeneluxConcentrationMultiple.lean).
For $0<a<q$, $b>0$, $k\ge0$ and $d=|bq-ap^k|$, either
$a^2d>2^{96}$ or $5bd>q$. Two further exclusions follow from
[factoring a sum of cubes](../three/Three/BeneluxConcentrationCube.lean)
and [the Sophie Germain identity](../three/Three/BeneluxConcentrationFourth.lean).
For nonnegative $k,t$ the equalities $j=2e+3k$ and $s=2+2p^{2e}t^3$
cannot hold together. The same applies to $j=2e+4k$ and
$s=2+8p^{2e}t^4$.

### Prime powers near multiples

Take either ordering of $p,q$ and suppose $q^m=t p^k\pm c$ with
$t,c,k\ge1$ and $2c\le p^k$. Set $A=tc^2+c-1$. The
[uniform bounds](TwoNearSharp.lean) are

$$
X^2<2^{158}A^5,\qquad X\ge2^{324}\ \Longrightarrow\ A>2^{98}.
$$

For $X<2^{61}$ the first bound is automatic. Otherwise $p\le2q^m$
forces $p^e\le q^m$ by the separation result, so $V=p^j$.
Since $p^k\le(q^m)^2$ and $V\ge X^2$, we have $(p^e)^2p^k\mid V$.
The congruence $(q^m)^2\equiv c^2\bmod p^k$ and the
[signed residue estimate](../three/Three/BeneluxConcentrationCofactor.lean)
give $p^k<s c^2$. Thus $q^m\le t(sc^2-1)+c\le sA$.
Apply the joint bounds to $X\le PsA$.

### Testing two-prime centers by remainders

For every $X=p^e q^m$ with distinct primes and $e,m>0$,
[one prime must be at least 256](TwoSmall.lean).
The proof works with the prime powers themselves. Write $H=p^e$,
$Q=q^m$ and $V=p^a q^b$, choosing the order with $a\ge9e$.
Since $X>1000$ and $V^5<T=2^{147}X^{13}$, we have $b<6m$.
[Round up](PowerRemainder.lean) $b$ to $2dm$ with $1\le d\le3$
and $a$ to $(i+2d)e$ with $i\ge3$. Then

$$
R=p^{(i+2d)e-a}q^{2dm-b}\mid HQ^2,\qquad
VR=H^i X^{2d},\qquad 2R<X^2-1.
$$

Multiplying $2V\equiv2\pmod{X^2-1}$ by $R$ gives the
[necessary conditions](RemainderNecessity.lean)

$$
H^{45}<T,\quad H^{5(i+1)}<T,\quad
(2H^i\bmod (X^2-1))=2R\mid 2X^2.
$$

One remainder tests a whole interval of $a$ and removes $b$.
If both primes were below 256, the bound
$X^8<2^{464}\max(p,q)^{17}$ would give $X<2^{80}$ and hence
$H<2^{27}$. Lean checks [every ordered pair of distinct primes below 256](RemainderRows.lean)
and [the bounds for the search](RemainderSound.lean).

### Odd multiples and odd offsets

**If $q^m=t p^k\pm c$ with $k\ge1$ and $t,c$ positive and odd,
[then $tc>15$](TwoDistance.lean).** No further size condition is needed.

Suppose $tc\le15$. Parity forces one prime to be two, so the odd prime
is at least 256. If $p^k<2c$ then $p<30$ and $q\le 2tc+c\le45$,
which is impossible. The bound for prime powers near multiples now gives
$X<2^{100}$. Both $p^k$ and $q^m$ are at most $X$, so any power of
the odd prime involved has exponent at most twelve.

For $p=2$, the [test](DistanceTest.lean) uses the entire value
$q^m=t2^k\pm c$. For $q=2$, it checks exact $k$th roots of
$(2^m\pm c)/t$ by binary search. In either direction the remainder
test allows the tenfold jump at either prime. Lean checks
[all 18 pairs $(t,c)$](DistanceRows.lean) and
[coverage of both directions](DistanceSound.lean).

One center needs [an endpoint check](DistanceException.lean).
At $X=4304=2^4\cdot269$ the only possible quotient surviving the
center congruence and size bounds is $V=2^{60}$. Then $2423\mid Y+1$
but $2423\nmid X+1$, contradicting the support equality on the right.

### Excluding adjacent prime powers

**There is no all-dividing match with $X=p^e q^m$ and
$q^m=p^k\pm1$ for positive $e,m,k$.**
The earlier, independent calculation takes $t=c=1$. This gives
$X<2^{79}$ and hence $e+k\le79$ because
$X\ge p^{e+k-1}$. We also have $m\le79$.

1. One prime is two. The [odd prime power](AdjacentOdd.lean) adjacent
   to a power of two is either a prime or $3^2=2^3+1$. Write
   $X=2^u r^w$ with $r$ the odd prime.
2. The [necessary conditions](AdjacentNecessary.lean) give
   $V=2^a r^b$, $X^2\le V$, $V^5<2^{147}X^{13}$ and
   $V\equiv1\bmod (X^2-1)$. The tenfold jump gives $a\ge9u$ or
   $b\ge9w$. Both $a$ and $b$ are less than 235.
3. The [finite check](AdjacentScan.lean) covers both orientations of
   the two primes and the two exceptional placements of nine. For
   fixed $b$ and $A\le a\le A+7$, the residue of $2^{A+7}r^b$ modulo
   $X^2-1$ must be at most $2^7$. A single remainder thus tests
   eight exponents. The Lean kernel checks each row.
4. The [coverage proof](AdjacentCover.lean) justifies the stopping
   bounds and [the final theorem](Adjacent.lean) proves
   `match_two_no_neighbors` without any size hypothesis.

### When the center quotient is a square

If $V=z^2$ and $n$ is either $x$ or $x+2$, then
[$n$ divides $(z-1)(z+1)$](ConcentratedSupportSplit.lean).
The gap gives a lower bound for the gcd with each factor,

$$
X<2^{85}\gcd(n,z-1)^5,\qquad X<2^{85}\gcd(n,z+1)^5.
$$

For every decomposition $n=u q^a$ with $q$ prime, the resulting
bound is $X<2^{90}u^5$. In particular both endpoints must have more
than one prime factor for $X\ge2^{90}$.

### When an endpoint quotient is a square

If either $U$ or $W$ is a square and $X=P_0 q^m$ with $q$ prime and
$P_0^9\mid V$, [then $X<2^{208}$](ConcentratedSupportCut.lean).
The same cutoff holds for $X=p^e q^m$ and $V=p^j$. In that case
[$X\ge2^{46}$ forces $m=1$](ConcentratedSupportPure.lean).

More generally a square at either endpoint forces
[two distinct primes of $X$](ConcentratedSupportTwo.lean) with
$v_p(Y)<10v_p(X)$ when $X\ge2^{239}$. For $X\ge2^{3085}$ the same
conclusion holds with $v_p(Y)<3v_p(X)$.

## Counting all-dividing pairs

The number of pairs below a given center cutoff can be bounded
without restricting the prime divisors of $E$. Count distinct pairs
$(x,y)$ with $X<2^n$ satisfying all three support equalities, $x<y$,
and all three divisibilities. The count includes all larger partners.
The following [uniform bounds](DividingRates.lean) apply to any
finite set of such pairs.

| Minimum $n$ | Maximum number of pairs |
| ---: | ---: |
| $220$ | $2^{n-1}$ |
| $1{,}000$ | $2^{\lfloor3n/4\rfloor}$ |
| $4{,}096$ | $2^{\lfloor2n/3\rfloor}$ |
| $1{,}200{,}000$ | $2^{\lfloor3n/5\rfloor}$ |

These estimates still allow exceptional pairs. They complement the
[absolute bound on the larger entry](../three/README.md) by limiting
the number of pairs in the remaining range.

For the [parameterized bound](DividingCount.lean), set

$$
B=\left\lfloor\frac{9328n}{15625}\right\rfloor+32,\qquad
B+2n\le(r+2)T,
$$

where $r,T$ are any nonnegative integers. Then the number of pairs
is at most $B\,2^{B+T+r}$. At $n=1000$ take $B=628$, $r=49$ and
$T=52$ to get the verified bound $2^{739}$. Taking $r+2$ and $T$
close to $\sqrt{B+2n}$ gives exponent $0.596992n+O(\sqrt n)$.

To see why the bound holds, set $N=s-2$. The height estimate gives
$s<2^B$, and $2V+N=sX^2$ gives $V<2^{B+2n}$. Every prime of $V$
divides $X$. Thus $p\mid V$ implies $p\mid N$, while $p^2\mid V$
implies $p^2\mid N$.

Let $h=r+2$. For $1\le i<h$ put $d_i$ equal to the product of the
primes of $V$ whose exponents have remainder $i$ modulo $h$. The
[encoding](QuotientCode.lean) gives positive integers $u<2^T$ and $z$
with

$$
V=u^h d_1\prod_{i=2}^{h-1}d_i^i,\qquad
N=z d_1\prod_{i=2}^{h-1}d_i^2.
$$

Here $u$ collects the quotients of the exponents on division by $h$.
Fixing the factors recovers $V$ and $N$, and hence the
[original pair](QuotientRecords.lean) by the gap identity.
For $H<2^B$, the [counting lemma](QuotientCount.lean) uses

$$
\sum_{j=1}^H\left\lfloor H/j\right\rfloor\le BH,\qquad
\sum_{j=1}^H\left\lfloor H/j^2\right\rfloor\le2H.
$$

The first sum handles $z d_1\le H$. Each further squared factor
costs at most a factor of two. Including $u$ yields the stated count.

## Larger centers

Under the additional assumption $Y\mid X^n$, the multiplicities saved
in the spectral comparison give a smaller slope. The
[equal-weight estimates](CappedPair.lean) handle $n=10,11$.
The [positive square estimate](CappedLoss.lean) handles $n=14,15$.
[The rational version](CappedRational.lean) also handles
$Y^b\mid X^{a+b}$ with $b>0$, $a\ge5b$ and $X\mid Y$.

| $n$ | Arithmetic lower bound | Spectral upper slope, rounded up | Initial bound |
| ---: | --- | ---: | ---: |
| 10 | $X^{73}<2^{37}Y^{19}$ | $3.332993$ | $X<2^{65}$ |
| 11 | $2X^{11}<69Y^3$ | $3.354823$ | $X<2^{105}$ |
| 14 | $X^{183}<2^{79}Y^{53}$ for $X\ge2^{64}$ | $3.391372$ | $X<2^{627}$ |
| 15 | $X^{99}<2^{52}Y^{29}$ for $X\ge2^{210}$ | $3.404973$ | $X<2^{4421}$ |

[Fourteen.lean](Fourteen.lean) compares the exact inequalities including
their additive constants. For $n=15$, set $t=s-2$ and $r=t^7/V$.
The [seventh-power calculation](../three/Three/BeneluxFifteenRatio.lean)
gives $2r+256=sh$. Now $r\mid\gcd(t,r)^7$ and $\gcd(t,r)$ divides
$2h-256$. The case $h=128$ gives $64V=t^6$, excluded by the
[consecutive squares argument](../three/Three/BeneluxFourteenZero.lean).
This yields $V^6<2^{16}s^{35}$ at the required height, and hence the
last arithmetic bound in the table.

The refined bounds use [index 16](FineGap.lean) for $n=10$,
[index 32](FineEleven.lean) for $n=11$ and [index 50](FineFourteen.lean)
with thirteen repeated powers at the center for $n=14$.
These give $X<2^{47},2^{85},2^{606}$ respectively.
For $n=15$, the [endpoint quotient argument](FineOdd.lean) shows that
$UW$ has a prime divisor at least five. Accounting for that prime in the
[spectral estimate](FineFifteen.lean) gives $X<2^{4398}$.

For a single endpoint put $u=X$ on the left and $u=-X$ on the right.
The corresponding quotient $Q$ is given by $2Q=2+su(u+1)$.
An endpoint cap of $n$ forces $Q\mid(u-1)^{n-1}$. Interpolation gives
polynomials divisible up to a power of two by $Q$, $Q^2$ or $Q^3$.
The relative height estimates make two of them too small to be nonzero.
For example, the [eleventh-power certificates](EdgeCubic.lean) verify
explicit polynomial decompositions and Bézout identities at $u=0$.
If both polynomials vanish then $u$ divides a fixed nonzero integer
smaller in absolute value than $|u|$.

## Verification

Use the `three-single-interval` branch. From a clean checkout with Elan,
Git and Python 3.11 or later, run the following in the repository root.

~~~sh
lake exe cache get
python3 -I build.py
(
  cd three
  python3 -I prepare.py
  lake exe cache get
  LEAN_NUM_THREADS=3 lake build Three.BeneluxMassHeight Three.BeneluxMatchHeight \
    Three.BeneluxSmallMultiplier Three.BeneluxFourteenHeight Three.BeneluxFifteenHeight \
    Three.BeneluxQuarticDefect Three.BeneluxEndpointSeven Three.BeneluxTenthWindow \
    Three.BeneluxTripleParity Three.BeneluxQuarticCandidate Three.BeneluxQuarticNineScan \
    Three.BeneluxLocatorHalf Three.BeneluxLocatorSeventh Three.BeneluxFifth \
    Three.BeneluxThird Three.BeneluxBoundary Three.BeneluxTenCap \
    Three.BeneluxHighSigns Three.BeneluxHighParity \
    Three.BeneluxConcentrationBand Three.BeneluxConcentrationFar \
    Three.BeneluxConcentratedOrderPower Three.BeneluxConcentrationCofactor \
    Three.BeneluxConcentrationEndpoint Three.BeneluxConcentrationOrbit \
    Three.BeneluxConcentrationLong Three.BeneluxConcentrationCube \
    Three.BeneluxConcentrationFourth
)
python3 -I match.py
~~~

The first build checks the four-term project. The last command compiles
the files here and [replays](../VerifyMatch.lean) the new declarations
over that checked `FourBound` environment. It compares 182 theorems with
[independent statements](Reference.lean) and checks the dependency
closure for unexpected axioms, partial definitions and unsafe code.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Use `--full` for replay from an empty kernel. Use `--build-only` to
compile without replay or `--verify-only` to replay already compiled
objects. The earlier simultaneous eleventh-power exclusion is checked
separately by [the three-term verifier](../three/README.md#rebuild-and-verify).
