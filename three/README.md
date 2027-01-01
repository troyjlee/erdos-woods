# A smaller upper bound for three consecutive prime supports

Let $x<y$ be positive integers. Suppose that for each $i=0,1,2$ every prime dividing $y+i$ also divides $x+i$. Put $N=y+1$, the larger middle term. The Lean proof gives

$$\ln N < \frac{7}{12}\,2^{214{,}723}.$$

In particular, a pair of distinct triples with identical prime supports must satisfy

$$N < \exp\!\left(\frac{7}{12}\,2^{214{,}723}\right) < 2^{2^{214{,}723}}.$$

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

## A strict inequality for matching triples

Suppose $0<x<y$ and $x+s$ and $y+s$ have the same prime divisors for each $s=0,1,2$. Write $v_p(m)$ for the multiplicity of $p$ in $m$. Lean proves that there are **three distinct primes** $p_s\mid y+s$ such that

$$
\sum_{s=0}^{2}\frac{v_{p_s}(x+s)}{v_{p_s}(y+s)}<1.
$$

The [proof](Three/BeneluxTriplePrimes.lean) selects a minimizing prime at each position. In particular every chosen prime increases in multiplicity. The middle prime is coprime to both endpoints. If the two endpoint primes were equal, their square would divide 2.

The [integer form](Three/BeneluxTripleSum.lean) allows arbitrary nonnegative weights $i,j,k$ and a positive integer $n$.

$$
y^i\mid x^n,\quad (y+1)^j\mid(x+1)^n,\quad (y+2)^k\mid(x+2)^n
\quad\Longrightarrow\quad i+j+k<n .
$$

To get the prime witnesses, take $n$ to be the product of the three denominators and the weights to be $n$ times the minimizing ratios. Conversely the sum of any three admissible weights divided by $n$ is bounded above by the sum of the three ratios.

If $y+s\mid(x+s)^{e_s}$ for $s=0,1,2$, it follows that $\sum_s 1/e_s<1$. This rules out every permutation of $(2,3,6)$ and $(2,4,4)$, as well as $(3,3,3)$. It also rules out two square divisibilities regardless of the third exponent. The [square proof](Three/BeneluxTripleSquare.lean) needs only the middle support inclusion for the two endpoints. The [cube proof](Three/BeneluxTripleCube.lean) excludes simultaneous cubes with **no support assumption**.

### Proof of the weighted inequality

Reduce the weights if necessary to suppose that $i+j+k=n$. Put $g_s=\gcd(x+s,y+s)$. Each $g_s$ divides $y-x$. The middle gcd is coprime to the other two and the gcd of the endpoints divides 2. Thus [their product](Three/BeneluxTripleProduct.lean) satisfies

$$
g_0 g_1 g_2 < \begin{cases}y & y\text{ odd},\\ 2y & y\text{ even}.\end{cases}
$$

At a position of weight $w$ put $X=x+s$, $Y=y+s$ and $g=g_s$. The hypothesis $Y^w\mid X^n$ gives $Y^w\mid g^n$. Multiplying already contradicts the odd case. If $X\nmid Y$, choose a prime $p\mid X/g$. Matching supports give $p\mid Y$ and $p\nmid Y/g$. Consequently the [stronger divisibility](Three/BeneluxTripleLoss.lean) holds,

$$
p^{n-w}Y^w\mid g^n .
$$

For even $y$ there are two cases.

* If neither endpoint divides its partner, the two extra factors contribute at least $2^{2n-i-k}\ge2^n$.
* Otherwise the [mixed fourth-power exclusion](Three/BeneluxTripleMixed.lean) gives $y+1\nmid(x+1)^4$, so $4j<n$. If the middle entry also divided its partner, both $4i<n$ and $4k<n$ would follow, contradicting the sum of the weights. Hence the middle position has a decreasing prime. It is odd, so its contribution is at least $3^{n-j}\ge2^n$.

In either case $(g_0g_1g_2)^n\ge(2y)^n$, a contradiction. The strict inequality is a necessary condition on counterexamples. The three-term case remains open.

## Divisibility in the reverse direction

Write $X_s=x+s$ and $Y_s=y+s$ for the three corresponding entries. Matching supports give divisibilities in **both** directions. A forward exponent $e_s$ satisfies $Y_s\mid X_s^{e_s}$ and a reverse exponent $f_s$ satisfies $X_s\mid Y_s^{f_s}$. For instance, the least reverse exponent is the ceiling of the largest ratio $v_p(X_s)/v_p(Y_s)$ over the common primes.

Suppose all three forward exponents can be taken to be 4. For **any** positive reverse exponents, [fourth_reverse](../Interval.lean) gives

$$
\sum_{s=0}^2 \frac{1}{4f_s-1} <
\begin{cases}125/462 & y\text{ even},\\ 25/99 & y\text{ odd}.\end{cases}
$$

In particular $(2,3,7)$ misses even the larger cutoff by $1/4158$. This rules out that reverse pattern, $(2,4,4)$, $(3,3,3)$ and any two reverse squares, in every order. For positive starts, the forward divisibilities already imply the support inclusions used to establish $y>2^{56}$.

There are also two exclusions for matching triples without a fourth-power hypothesis. In any order, [two forward cubes](Three/BeneluxReverse.lean) rule out a reverse square at the remaining position, and [two reverse squares](Three/BeneluxReverseSquare.lean) rule out a forward square there. In the first case [subtracting the cube quotients](Three/BeneluxReverseDifference.lean) and using the bound on the gcd product forces the remaining gcd squared below $2x$. A reverse square would force it to be at least $2x$.

### Why the reverse bound holds

Let $X=x+1$, $Y=y+1$ and write $u,v,w$ for the three integers $X_s^4/Y_s$ in order. Put $m=u+w-2v$ and $T=w-u$. In the [integer expression](Three/BeneluxFourthDifference.lean)

$$R=216T-144mX-5m^2$$

the first two terms of the expansion cancel. Since $T$ and $m$ have the same parity, a positive $R$ is at least 16. For $Y\ge 3000X$ the [polynomial estimates](Three/BeneluxFourthHeight.lean) give

$$
0<R\bigl(Y(Y^2-1)\bigr)^2\le 672X^5Y^3+1440XY^5.
$$

Including the smaller ratios gives $Y^3<45X^5$ and $y^3<46x^5$ for $y\ge 10^8$. In our range $46^{10}<2^{56}<y$, hence $y^{29}<x^{50}$.

Now let $n$ be a positive common multiple of the $4f_s-1$, put $i_s=n/(4f_s-1)$ and write $S=\sum_s i_s$. Since $X_s^{4i_s}\mid Y_s^{n+i_s}$, [combining both directions](Three/BeneluxJoint.lean) gives
$X_s^{12i_s}Y_s^{n-3i_s}\mid g_s^{4n}$ with $g_s=\gcd(X_s,Y_s)$. Multiplication yields

$$
x^{12S}y^{3n-3S}<(\lambda y)^{4n},\qquad
\lambda=\begin{cases}2 & y\text{ even},\\1 & y\text{ odd}.\end{cases}
$$

Substituting the height estimate and $2^{56}<y$ gives the stated [bound on $S/n$](Three/BeneluxReverseSum.lean). The [more general version](Three/BeneluxReverseRatios.lean) replaces each summand by $a_s/(4f_s-a_s)$ if $X_s^{a_s}\mid Y_s^{f_s}$ and $0\le a_s\le f_s$. With matching supports there are [three distinct primes](Three/BeneluxReversePrimes.lean) decreasing in multiplicity for which this holds with $a_s=v_{p_s}(Y_s)$ and $f_s=v_{p_s}(X_s)$.

## Square classes of matching entries

Let $0<x<y$ be the starts of two triples with identical prime supports at corresponding positions. For each $i$ write

$$
(x+i)(y+i)=d_i t_i^2
$$

with $d_i$ squarefree. The following conclusions use no bound on exponents.

* [The three $d_i$ are distinct](Three/BeneluxOverlapPair.lean). Equivalently the four entries in any two columns have nonsquare product.
* [The product of all six entries is nonsquare](Three/BeneluxPairs.lean). The two middle entries together are coprime to the four endpoints, so a square product would force the product of the four endpoints to be square.
* [Some prime $p\ge11$ divides one of the $d_i$](Three/BeneluxOverlapEleven.lean). That prime divides both entries of the column and their gap. Its multiplicity is odd in one entry and even in the other.

### Why the square classes differ

The [Pell argument](Three/BeneluxOverlapPell.lean) proves that a solution $A^2-D B^2=1$ with $A>1$, $B>0$ and every prime of $B$ dividing $D$ is fundamental. Indeed, a proper power would be a prime power step from another positive solution. A doubling introduces a prime of the earlier first coordinate, which is coprime to $D$. At a step of odd prime index $p$, the factor multiplying the second coordinate splits into two integers larger than one. Reduction modulo primes of $D$ forces both factors to be divisible by $p$, contradicting the Pell equation.

For two positive integers $U<V$ one below squares with the same prime divisors, a square product $UV$ would give $U=D B_1^2$ and $V=D B_2^2$ with $D=\gcd(U,V)$. Both $B_i$ are supported on $D$, so the two solutions would have to be the same fundamental solution. Apply this observation to the two starts, using $4x(x+1)=(2x+1)^2-1$ for consecutive positions and $x(x+2)=(x+1)^2-1$ for the endpoints.

### Why a prime at least eleven occurs

At an odd prime on one column, [the other two squarefree representatives](Three/BeneluxOverlapResidue.lean) must be nonzero squares modulo that prime. If every change of parity were confined to $2,3,5,7$, the $d_i$ would all divide 210. Lean [checks triples drawn from the sixteen possible values](Three/BeneluxOverlapSmall.lean) against pairwise distinctness, these residue tests and the restrictions modulo 3 and 8. Only the middle class 7 with endpoint classes 1 and 2 in some order remains.

Since 2 and 7 are nonsquares modulo 5, none of the six entries could be divisible by 5. Both middle entries must therefore be 2 or 3 modulo 5. Their product is a nonzero square modulo 5, contradicting the middle class 7.

### If only one odd prime changes parity

Assume there is just one odd prime $p$ for which $v_p(x+i)$ and $v_p(y+i)$ differ in parity at any position. It divides just one position because it is odd. For the other two, the only possible classes are 1 and 2. [Lean proves](Three/BeneluxOverlapSingle.lean) that the three classes in some order are exactly $1,2,p$.

| Condition on the starts | Restriction on $p$ | Further conclusion |
| --- | --- | --- |
| $x\equiv y\pmod 8$ | $p\equiv1\pmod{24}$ and $p\ge73$ | If $5\mid y-x$, then $p\ge241$ |
| $x\not\equiv y\pmod 8$ | $p\equiv7\pmod{24}$ and $p\ge31$ | The middle class is $p$ and $5\mid y-x$ |

A [twice-square column](Three/BeneluxOverlapTwo.lean) forces every odd prime on either other column to be $1$ or $7$ modulo 8, since 2 is a square modulo that prime. Both entries of the twice-square column are divisible by 6, and by 120 if it is the middle one. With no twice-square column, [two distinct odd primes](Three/BeneluxOverlapStable.lean) must change parity at different positions.

The [test modulo 5](Three/BeneluxOverlapFive.lean) is useful even without a restriction on the number of changing primes. If $5\nmid y-x$, the two starts must be 1 and 2 in some order modulo 5. Both endpoint products are then 2 modulo 5, so neither can be a square. In the single-prime case the square is then in the middle. If $5\mid y-x$, the twice-square entries are both multiples of 30 and $p$ is 1 or 4 modulo 5, giving the stronger aligned bound in the table.

## Residues of matching triples

If $x$ and $y$ are **positive starts** of triples with matching prime supports, then [quadratic reciprocity](Three/BeneluxTripleParity.lean) gives

$$
x\equiv y\pmod8
\quad\text{or}\quad
(x\bmod 8,y\bmod 8)\in\{(0,6),(6,0)\}.
$$

This holds without any bound on the exponents. For odd starts, compare the Jacobi symbols with numerator $y+2$ and denominator $x$ and with these arguments interchanged. For each prime dividing $x$, the numerator reduces to $2$. For each prime dividing $y+2$, the opposite numerator $x$ reduces to $-2$. Repeat with the two starts exchanged and apply the supplementary laws. For even starts, one of the endpoints is twice an odd integer. Pair that odd integer with the middle entry of the opposite triple.

If the residues differ and the endpoints $i,j$ satisfy $Y_i\mid X_i^2$ and $Y_j\mid X_j^3$, then $8\mid X_i$ and $Y_j\equiv8\pmod{16}$. For $B=g_i^2/Y_i$ we have $Y_i=B(Y_i/g_i)^2$. Since $Y_i$ is twice an odd integer and $Y_i/g_i$ is odd, [the residue of $B$](Three/BeneluxTripleSixteen.lean) is $6\bmod16$ for $i=0$ and $10\bmod16$ for $i=2$. In particular $B\ge6$.

For starts in different residue classes, write the start congruent to $0$ as $2^r u$ and the start congruent to $6$ as $2^s v-2$, with $u,v$ odd. [A further reciprocity calculation](Three/BeneluxCrossOdd.lean) gives $u\equiv3$ and $v\equiv1\pmod4$. If $r$ is even and $s$ odd, then $v\equiv1\pmod8$. If $r$ is odd and $s$ even, then $u\equiv7\pmod8$.

For the square and cube at opposite endpoints and $x\not\equiv y\pmod8$, set $L=X_j^3/Y_j$ at the cube position. The [resulting restrictions](Three/BeneluxCrossRow.lean) are

| Square position $i$ | $y\bmod32$ | $L\bmod4$ | $y\bmod64$ if $v_2(X_i)$ is even | $L\bmod8$ if $v_2(X_i)$ is even |
| --- | ---: | ---: | ---: | ---: |
| 0 | 6 | 1 | 6 | 1 |
| 2 | 24 | 1 | 56 | 1 |

The same argument applies when the forward seventh power occurs at an endpoint $b$ with $v_2(Y_b)=7$. Suppose the other endpoint $a$ has $v_2(X_a)\ge9$ and the middle quotient is $M=X_1^n/Y_1$ for $n=2$ or $3$. Then $M\equiv383\pmod{512}$ except when $a=2$ and $n=2$, when the residue is 129. If $v_2(X_a)$ is even, the residues modulo 1024 are respectively 895 and 129.

## Mixed forward powers

Suppose the three supports match. Number the positions $i,j,k$ in any order. The first line below concerns $Y_i\mid X_i^2$, $Y_j\mid X_j^3$, $Y_k\mid X_k^7$. Here the 7 is a **forward** exponent. The lower bounds in the second column apply to every choice of reverse exponents with $X_s\mid Y_s^{f_s}$.

| Forward exponents at $i,j,k$ | Lower bounds on $f_i,f_j,f_k$ | Lower bound on $\max f_s$ | Lower bound on $\max f_s$ if $y$ is odd |
| --- | --- | --- | --- |
| $(2,3,7)$ | $(7,14,24)$ | 44 | 45 |
| $(2,4,5)$ | $(3,7,8)$ | 11 | 14 |

In fact, the last column applies unless **both** $y$ is even and $g_0g_1g_2=2(y-x)$. The proof uses the [exact gap condition](Three/BeneluxTightPowers.lean). The product divides $2(y-x)$, so if it reaches $y$ it must equal $2(y-x)$. For odd $y$ it divides $y-x$.

### From forward exponents to bounds on the starts

For $(2,3,7)$ the weights $21,14,6$ sum to 41 with common denominator 42. The [square and cube estimate](Three/BeneluxTightStep.lean) gives $y^3\le 2^{12}x^4$. Comparing with the gcd product rules out $X_s\mid Y_s$ at each position. Choose decreasing primes $p,q,r$ respectively. Their squares divide the corresponding smaller entries, so the primes are distinct. The [extra factors](Three/BeneluxTightLoss.lean) in the gcd product give

$$
2^{42}y>p^{21}q^{28}r^{36}\ge 30^{21}6^7 2^8\ge 2^{42}2^{87}.
$$

At this height the [second square and cube estimate](Three/BeneluxTightSharp.lean) gives $y^4\le128x^5$. For the shift $d=j-i$, let $X=X_i$, $Y=Y_i$, $K=X^2/Y$ and $N=(3K-d)Y-(K-3d)X$. Both $Y+d\mid dN$ and $g_i\mid N$ hold. Thus $4N/(Y+d)$ is a multiple of $g_i$. Scaling by 16 clears the denominators in the [next comparison](Three/BeneluxTightBalance.lean) for both distances 1 and 2.

For $(2,4,5)$ the [square and fourth-power estimate](Three/BeneluxTightFourth.lean) gives $y^2\le128x^3$. The [weights $10,5,4$](Three/BeneluxTightFive.lean) with denominator 20 give three decreases and $y>2^{42}$ by elementary arguments. The [verified lower bound](../Interval.lean) gives $y>2^{56}$ and excludes the common reverse tenth power.

### Combining the forward and reverse powers

Let $y^u\le x^v$ with $v>0$, and suppose $(g_0g_1g_2)^M<y^L$ for $M>0$. For any forward and reverse exponents with $e_sf_s>1$, Lean proves

$$
\sum_{s=0}^2\frac{u(e_s-1)+v(f_s-1)}{v(e_sf_s-1)}<\frac{L}{M}.
$$

Indeed $X_s^{e_s-1}Y_s^{f_s-1}\mid g_s^{e_sf_s-1}$. The [single-position proof](Three/BeneluxJointTerm.lean) also allows powers on the left of the two divisibilities. The [sum bound](Three/BeneluxJointSum.lean) follows by clearing the three denominators and multiplying.

For $(2,3,7)$ take $(u,v)=(341,435)$, using $y>2^{87}$ and $y^4\le128x^5$. With $(L,M)=(88,87)$ the sum excludes $f_i=f_j=f_k=28$. When the gcd product is below $y$, take $L=M=1$ and the sum excludes 41. The [individual bounds](Three/BeneluxTightIndividual.lean) retain the [extra factors](Three/BeneluxTightCharge.lean) from decreasing primes at the two other positions.

### When a reverse exponent must reach 45

Assume the forward powers are $(2,3,7)$. If the exact even gap condition $2\mid y$ and $g_0g_1g_2=2(y-x)$ fails, then $g_0g_1g_2<y$. The cost of the three decreasing primes now gives $y>2^{129}$. We [exclude a common reverse power of 44](Three/BeneluxTightOrdinary.lean) in every placement.

* For adjacent $i,j$, the [ninth-power estimate](Three/BeneluxTightAdjacent.lean) gives $y^9\le2^{10}x^{11}$. At distance two and $y\ge2^{250}$, the [endpoint estimate](Three/BeneluxSquareFar.lean) gives $y^9\le2^9x^{11}$.
* For odd $y$ and distance two, the odd denominators let us [cancel a factor of four](Three/BeneluxSquareOdd.lean) in the auxiliary equation. The [polynomial test](Three/BeneluxSquareCosts.lean) now has half-integral inputs. This gives $y^9\le2^{13}x^{11}$ already for $y\ge2^{129}$.

In these cases $y^{1148}\le x^{1419}$, which suffices in the sum bound with $L=M=1$. For the remaining even case, take $y<2^{250}$ with $i,j$ at opposite endpoints. From $y^4\le128x^5$ we have $y^{509}\le x^{645}$. There are [two possibilities](Three/BeneluxTightEven.lean).

1. If $3g_0g_1g_2<2y$, then $(g_0g_1g_2)^{1000}<y^{999}$. The sum bound with $(L,M)=(999,1000)$ suffices.
2. Otherwise the gcd product equals $y-x$, which is divisible by four. One endpoint has $X_s\equiv Y_s\equiv2\pmod4$. Removing the common factor of two supplies the extra factor $2^{43(e_s-1)}$ in the inequality $2^{43(e_s-1)}X_s^{e_s-1}Y_s^{43}\le g_s^{44e_s-1}$. On raising to the power 645 this factor alone exceeds $y^{110}$, enough to make the sum at least 1.

Thus outside the exact even gap some prime satisfies $v_p(X_s)>44v_p(Y_s)>0$, so $p^{45}\mid X_s$. Inside that gap [every power of two dividing $y-x$](Three/BeneluxTightDyadic.lean) divides both entries at one endpoint. Indeed $2(y-x)$ divides $x(x+1)(x+2)$ and one endpoint is twice an odd number. Together with the [residue restriction](#residues-of-matching-triples) this forces **both** starts to be $0$ or $6$ modulo 8 if all three reverse exponents are at most 44.

### Excluding reverse exponents at most 41

As a first step toward the bound of 44, suppose for a contradiction that all three reverse exponents can be taken to be 41. Then $y$ is even and $g_0g_1g_2=2(y-x)$. The following **conditional bounds** hold in every placement.

$$
x<2^{382},\qquad 2^{87}<y<2^{468}.
$$

The proof uses an estimate for the square and cube positions. The [adjacent comparison](Three/BeneluxTightAdjacent.lean) gives $y^9\le 2^{10}x^{11}$ for $y\ge 2^{106}$. For positions two apart, the [endpoint comparison](Three/BeneluxSquareFar.lean) gives $y^9\le 2^9x^{11}$ for $y\ge 2^{250}$. To handle the second case, normalize the shift to one. The coordinates in the polynomial test now have denominators dividing 2, 8, 8 and 32. After multiplying them all by 32, the [first quadratic](Three/BeneluxSquareResidue.lean) is a square modulo 16. If its value lies strictly between $-7$ and 1 it must be zero. The [second test](Three/BeneluxSquareResidue.lean) uses the [polynomial bounds](Three/BeneluxSquareCosts.lean) to rule out zero in the range needed.

If $y\ge 2^{468}$, either comparison gives $y^{4202}\le x^{5148}$. The sum inequality with $L/M=469/468$ contradicts the common reverse power 41. The gcd exponents $41e_s-1$ are $81,122,286$. Scaling each divisibility to the common exponent $1{,}413{,}126$ gives the [comparison](Three/BeneluxTightComparison.lean)

$$x^{70258}<2^{1413126}y^{54326}.$$

This proves the bound on $x$. For each position, the [integer](Three/BeneluxTightGap.lean)

$$R_s=\frac{g_s^{41e_s-1}}{X_s^{e_s-1}Y_s^{40}}$$

satisfies $R_s<2^{41e_s-1}$. If one quotient reached its limit, that factor would use up the entire factor of two in the product bound. The sum test with right hand side 1 would give a contradiction. For $a=v_p(X_s)$ and $b=v_p(Y_s)$, the [multiplicity in $R_s$](Three/BeneluxTightValuation.lean) is $40(e_sa-b)$ for $a\le b$ and $(e_s-1)(41b-a)$ for $a>b$. For every prime at least 512, the [prime bound](Three/BeneluxTightSmooth.lean) forces $b=e_sa$. Thus every prime factor of each quotient $X_s^{e_s}/Y_s$ is less than 512.

### A finite test for reverse exponent 41

At the square and cube positions put $K=X_i^2/Y_i$ and $L=X_j^3/Y_j$. The [reduction](Three/BeneluxTightFinite.lean) requires

$$
2^{47}\le K<2^{300},\qquad 2^{114}\le L<2^{695}.
$$

To generate candidates, at any position put $r=X_s/g_s$, $A=\gcd(g_s,r)$ and $D=A^{40}/r$. The [factorization](Three/BeneluxTightForm.lean) gives $D\mid A^{39}$, $Ar\mid X_s$ and $X_s^{e_s}/Y_s=A^{e_s-1}r^{e_s}I$ for a positive integer $I$. Using $C,t,E,J$ at the cube position gives the [finite ranges](Three/BeneluxTightBoxes.lean)

$$
\begin{aligned}
K &= A(A^{40}/D)^2I, & 2\le A\le52,\quad & DI^{40}<2^{81},\quad 1\le I\le4,\\
L &= C^2(C^{40}/E)^3J, & 2\le C\le146,\quad & E^2J^{40}<2^{122},\quad 1\le J\le8.
\end{aligned}
$$

One more use of the gcd product makes the test small. Put $R=DI^{40}$ and $S=E^2J^{40}$. [Keeping their contributions](Three/BeneluxTightTrade.lean) gives

$$
x^{70258}R^{17446}<2^{1413126}y^{54326},
\qquad x^{70258}S^{11583}<2^{1413126}y^{54326}.
$$

For $y$ below $2^{250}$ use the fourth-power comparison, and at or above it use the ninth-power comparison. The resulting [bounds](Three/BeneluxTightFilter.lean) imply

$$
\begin{aligned}
KR^4 &<2^{340} &&\text{or} & KR^6 &<2^{520},\quad K<2^{180},\\
LS^6 &<2^{766} &&\text{or} & LS^9 &<2^{1174},\quad L<2^{400}.
\end{aligned}
$$

Since $(AI)^{81}=KR^2$ and $(C^2J)^{122}=L^2S^3$, this [restricts the bases](Three/BeneluxTightSmall.lean) to $AI\le16$ and $C^2J\le58^2$.

The [divisor generator](Three/BeneluxTightDivisors.lean) uses factorizations checked in Lean. For $d=|i-j|$, the [cross checks](Three/BeneluxTightCross.lean) give $\gcd(A,C)=1$, $A\mid d(L-d^2)$ and $C\mid d(K\pm d)$ for one sign. Also $K^2\le4L$ and $\lfloor L/K\rfloor$ lies within 7 of $X_i$, a multiple of $Ar$. Thus
$(\lfloor L/K\rfloor+7)\bmod Ar\le14$.

Lean proves that [every possible pair](Three/BeneluxTightSound.lean) occurs in this [enumeration](Three/BeneluxTightTraversal.lean). The [three kernel checks](Three/BeneluxTightChecked.lean) cover $2\le C\le20$, $21\le C\le39$ and $40\le C\le58$. No pair passes. This [excludes the common reverse power 41](Three/BeneluxTightExclusion.lean) in every permutation, with no size hypothesis.

### Excluding the common reverse exponent 42

For forward $(2,3,7)$ the [stronger exclusion](Three/BeneluxNextExclusion.lean) gives a prime $p$ and a position $s$ such that

$$
v_p(X_s)>42v_p(Y_s)>0,\qquad p^{43}\mid X_s.
$$

The [height calculation](Three/BeneluxNextHeight.lean) bounds the larger start for three possible common reverse exponents. At a threshold $2^H$ the uniform ninth-power estimate would give $y^{9H-10}\le x^{11H}$. The gcd sum would then exceed $(H+1)/H$.

| Assumed common reverse exponent | Bound used in the proof | Status for matching triples |
| --- | --- | --- |
| 42 | $y<2^{649}$ | Excluded by the finite test below |
| 43 | $y<2^{1027}$ | Excluded by the 37 interval checks |
| 44 | $y<2^{2324}$ | Only the exact even gap remains possible |

For exponent 42 replace 40 by 41 in the definitions of $D,E$ and use $R=DI^{41}$ and $S=E^2J^{41}$. The three exponents $83,125,293$ give the [joint inequality](Three/BeneluxNextTrade.lean)

$$
x^{147513}R^{36625}S^{24319}<2^{3039875}y^{115796}.
$$

The [new quotient bounds](Three/BeneluxNextFilter.lean) give $K<2^{414}$ and $L<2^{946}$. They also imply $AI\le34$ and $C^2J\le211^2$. The [full list of conditions](Three/BeneluxNextBoxes.lean) includes

$$
\begin{aligned}
KR^5 &<2^{434} &&\text{or} & KR^{10} &<2^{886},\quad K<2^{186},\\
LS^8 &<2^{1045} &&\text{or} & LS^{16} &<2^{2135},\quad L<2^{404}.
\end{aligned}
$$

To keep the kernel computation short, first [bound the divisors](Three/BeneluxNextCaps.lean) using each alternative separately. For example, $KR^5=A^{83}D^3I^{206}<2^{434}$ implies $A^{27}DI^{68}<2^{145}$. In the second alternative the [smaller bounds](Three/BeneluxNextShort.lean) give $AI\le15$ for the square test or $C^2J\le550$ for the cube test.

The [enumeration](Three/BeneluxNextTraversal.lean) uses $D\mid A^{40}$ and $E\mid C^{40}$. The [coverage proof](Three/BeneluxNextSound.lean) shows that the bounds and congruences retain every possible pair of quotients. Lean checks [seven consecutive ranges](Three/BeneluxNextChecked.lean) of thirty cube bases each, covering $2\le C\le211$. No pair survives the remainder test.

### Excluding the common reverse exponent 43

For every permutation of the forward powers $(2,3,7)$, [Lean proves](Three/BeneluxScanExclusion.lean) that a matching pair has some position $s$ and prime $p$ with

$$
v_p(X_s)>43v_p(Y_s)>0,\qquad p^{44}\mid X_s.
$$

Suppose all three reverse powers are at most 43. The [reduction](Three/BeneluxScanBounds.lean) gives a square quotient $K=A^{85}I/D^2$ and a cube quotient $L=C^{128}J/E^3$, where $D\mid A^{41}$ and $E\mid C^{41}$. Here $2\le A\le232$ and $2\le C\le3530$. Retaining both residuals $R=DI^{42}$ and $S=E^2J^{42}$ in the gcd comparison gives the [joint bound](Three/BeneluxScanNarrow.lean)

$$
K^9A^{75}C^{100}J^{50}\le2^{151}L^5.
$$

Since $L\le C^{128}J$, we get $K^9A^{75}\le2^{151}C^{540}$. For $C\ge29$ we also have [a comparison](Three/BeneluxScanSizes.lean) $L^7\le2^{11}K^{16}$. Taking seventh powers in the joint bound now gives $A^{525}C^{700}\le2^{1112}K^{17}$. Thus a whole interval of cube bases gives an upper bound on $K$ from its right endpoint and, above 28, a lower bound from its left endpoint.

Lean proves that the [row generator](Three/BeneluxScanRows.lean) covers all possible quotients and that the [interval tests](Three/BeneluxScanSound.lean) retain any matching pair. The [kernel checks](Three/BeneluxScanChecked.lean) cover 37 consecutive intervals, from $[2,5]$ through $[3090,3530]$. No pair passes the size, congruence and remainder tests for either distance. The [two Python implementations](reverse-search/README.md) give independent numerical checks. The Lean proof uses no Python output.

### Restrictions at reverse exponent 44

Keep the forward powers $(2,3,7)$ in any order and suppose $X_s\mid Y_s^{44}$ at every position. The maximum of the least reverse exponents is then exactly 44. This case remains open. We know $y<2^{2324}$ and the [exact even gap condition](#when-a-reverse-exponent-must-reach-45) holds.

At each position take the product of all prime powers whose positive multiplicity is unchanged. [Lean proves](Three/BeneluxNeutralFive.lean) the joint bound

$$
N_s=\prod_{\substack{p\mid X_s\\v_p(X_s)=v_p(Y_s)}} p^{v_p(X_s)},\qquad
N_i N_j N_k\le3.
$$

For a forward power $e$ the gcd identity gives the integer residual
$g_s^{44e-1}/(X_s^{e-1}Y_s^{43})$. An unchanged prime power $p^a$ contributes exactly $p^{43(e-1)a}$ to this integer. Raising the three gcds to the common power $87\cdot131\cdot307$ gives the [comparison](Three/BeneluxAligned.lean)

$$
x^{162017} N_i^{1729331} N_j^{2296974} N_k^{2940426}
<2^{3498879} y^{130990}.
$$

The [first bound](Three/BeneluxNeutral44.lean) rules out a product of at least 6. It would contribute at least $2^{4100000}$ since $6^2\ge2^5$. This contradicts $y^9\le2^{10}x^{11}$ in the large range. Below $2^{250}$, the estimate $y^4\le2^7x^5$ suffices.

[To exclude 5](Three/BeneluxNeutralFive.lean), the same comparison first rules it out at the cube and seventh power. At the square, write $X=X_i$, $Y=Y_i$, $g=\gcd(X,Y)$ and

$$
R=\frac{g^{87}}{XY^{43}},\qquad B=\frac{g^2}{Y},\qquad K=\frac{X^2}{Y}.
$$

If 5 had unchanged multiplicity, we would have $2^{99}\le5^{43}\le R<2^{102}$. The comparison gives $2^{180}\le y<2^{250}$ and $2^{100}\le K<2^{160}$. The ninth-power estimate would give a contradiction, so the square and cube must be at opposite endpoints. The starts must differ modulo 8, since otherwise the factor of 2 from one endpoint would already make the product at least 10. But $B^{87}=KR^2$ gives $10<B<22$, incompatible with [the required residues](Three/BeneluxTripleSixteen.lean) $B\equiv6$ or $10\pmod{16}$.

A product of 4 would require either an unchanged power $2^2$ or two positions at which the multiplicity of 2 stays equal to one. Neither is possible for starts that are $0$ or $6$ modulo 8. Thus across all three positions at most one prime can keep its positive multiplicity, which must be one. In the case $x\not\equiv y\pmod8$ only 3 can do so, and its exponent in the comparison rules out the seventh-power position.

When $x\equiv y\pmod8$, one endpoint has $v_2(X_s)=v_2(Y_s)=1$. Its factor of 2 leaves no room for an unchanged odd prime anywhere. Keeping its exact exponent in the comparison gives three [height bounds](Three/BeneluxAligned.lean).

| Forward power at the endpoint with both valuations equal to 1 | Bound on the larger start |
| ---: | ---: |
| 2 | $y<2^{1222}$ |
| 3 | $y<2^{860}$ |
| 7 | $y<2^{450}$ |

When the starts differ modulo 8, the [reciprocity restrictions](#residues-of-matching-triples) apply. They also hold without assuming a reverse bound.

## Three reverse squares

If $X_s\mid Y_s^2$ for $s=0,1,2$ and the prime supports match, then **none** of the three forward cubes can hold. In fact there are [three distinct primes](Three/BeneluxReverseTriple.lean) $p_s\mid Y_s$ satisfying

$$v_{p_s}(Y_s)>3v_{p_s}(X_s) \qquad(s=0,1,2).$$

If $x\mid y^2$ and $x+2\mid(y+2)^2$, a [forward cube in the middle](Three/BeneluxReverseCentral.lean) is impossible. With $X=x+1$, $Y=y+1$ and $A=X^3/Y$, both endpoint gcds divide $A-1$. The [two reverse squares](Three/BeneluxReverseCenter.lean) make $m=4(A-1)^2/(X^2-1)$ integral. Then $\gcd(A,X^2)\mid m+4$, so $A^2\mid(m+4)^3$. The [height comparison](Three/BeneluxReverseCenterCost.lean) rules this out for $x\ge512$. The initial range handles smaller starts.

For an [endpoint cube](Three/BeneluxReverseEndpoint.lean) write $X,Y$ for that pair, $s=1$ for the left endpoint and $s=-1$ for the right. Put $A=X^3/Y$ and $u=X/\gcd(X,Y)$. The [neighbouring entries](Three/BeneluxReverseNeighbors.lean) show the following quotient is an integer.

$$M=\frac{4(A+3sX+2)^2}{(X+s)(X+2s)}.$$

Two distinct primes $p,q$ increasing at the neighbours divide $M$. The [divisibility argument](Three/BeneluxReverseDrops.lean) and [reduction](Three/BeneluxReverseReduction.lean) give $M=8+ru^2$, $A=u^5e$, $e\mid4r^2$ for positive integers $r,e$. The [residue bound](Three/BeneluxReverseSlope.lean) $rpq\ge20$ leads to the [finite limits](Three/BeneluxReverseEstimate.lean)

$$u\le80,\qquad ru^2\le5u^2+27u+40.$$

The equation for $M$ is quadratic in $sX$ with discriminant $M(M+16(A-1)(A-4))$. A [kernel computation](Three/BeneluxReverseTable.lean) and [root bound](Three/BeneluxReverseRoots.lean) exclude $X\ge999$, including the linear case $M=36$. For smaller $X$, the cube condition would put the larger start in the initial range.

An independent [cube and fourth-power argument](Three/BeneluxReverseQuartic.lean) uses just two reverse squares to bound the remaining gcd when those same two positions have forward exponents 3 and 4. It [subtracts an integral multiple](Three/BeneluxReverseStencil.lean) of the cube quotient from the fourth-power quotient and uses its [residues](Three/BeneluxReverseResidues.lean) to [fix this difference](Three/BeneluxReversePin.lean) if the remaining gcd is too large. The [third reverse square](Three/BeneluxReverseWindow.lean) would force exactly that lower bound.

### Fourth powers at both endpoints

With all three reverse squares, the [endpoint theorem](../Interval.lean) excludes simultaneous forward fourth powers on the left and right. It only needs equality of the middle prime supports. Write $X=x+1$, $Y=y+1$ and let $A,B$ be the two endpoint fourth-power quotients. The middle reverse square gives $X\mid B-A-2$. Write $B-A=2+dX$.

The [gcd estimates](Three/BeneluxReverseOuterHeight.lean) force $X^{19}\le256Y^{10}$ and $d^4\le3X$. The [endpoint identity](Three/BeneluxReverseOuter.lean) would make

$$16X^6-2dX^5+28X^4-12dX^3+(d^2-8)X^2+2dX$$

a square. The [discriminant proof](Three/BeneluxReverseOuterGap.lean) matches the four leading terms of its square root, clears denominators and puts the value strictly between consecutive squares.

## A possible route through two consecutive positions

[Benelux.lean](Three/Benelux.lean) gives a **conditional reduction**. Call $0<a<b$ a Benelux pair if $a,b$ have the same prime divisors and $a+1,b+1$ do too. Write

$$R(n)=\prod_{\substack{p\mid n\\p\ne 2}}p,\qquad
F(a,b)=\prod_{\substack{p\mid b-a\\p\nmid b(b+1)}}p,$$

with products over primes. Consider the following proposed bound for every Benelux pair.

$$F(a,b)\le\min(R(b),R(b+1)).$$

**The bound is proved outside a finite interval. The general case is open.** The theorem `sufficient` proves that it would settle the three-term problem. Indeed, a match $x<y$ yields Benelux pairs $(x,y)$ and $(x+1,y+1)$. Every odd prime of $y+2$ divides the gap and neither $y$ nor $y+1$. The same reasoning applies to $y$ in the second pair. Thus

$$R(y+2)\le F(x,y),\qquad R(y)\le F(x+1,y+1).$$

The proposed bound would force $R(y)=R(y+2)$. The two odd radicals are coprime, so both would be one. For $y>2$ the numbers $y,y+2$ cannot both be powers of two. Lean handles the small cases separately.

For a concrete way to study the bound, put $u=\gcd(a,b)$ and $v=\gcd(a+1,b+1)$. The theorems `gap_dvd` and `determinant` give

$$F(a,b)\ \bigg|\ D,\qquad D=\frac{b-a}{uv}
=\frac b u\frac{a+1}v-\frac a u\frac{b+1}v.$$

The classical family $a=2^k-2$, $b=(a+1)^2-1$ with $k\ge2$ has $u=a$, $v=a+1$, so $D=1$. For $(75,1215)$ we have $u=15$, $v=76$ and again $D=1$. These cover the first-kind pairs in [Hercher's Table 1](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher3/hercher15.pdf). The calculation for these examples supplies no universal bound on $D$.

### Using the two overlapping pairs

[Lean proves a weaker sufficient condition](Three/BeneluxShared.lean). For a Benelux pair $a<b$, only consider gaps divisible by 6 and ask for the two bounds

$$
\gcd(F(a,b),b+2)\le R(b),\qquad
\gcd(F(a,b),b-1)\le R(b+1).
$$

These are open hypotheses. The original bound implies both. The new inequalities allow primes of $F$ that miss the relevant outside entry to be discarded.

To see why they suffice, let $x<y$ be a three-term match and set $\Delta=y-x$. The matched positions containing 2 and 3 give $6\mid\Delta$. Let $E$ be the product of the distinct primes of $\Delta$ outside $y(y+1)(y+2)$. The fresh-prime products split exactly as

$$
F(x,y)=R(y+2)E,\qquad F(x+1,y+1)=R(y)E.
$$

Every odd prime of either endpoint divides the gap and misses the other two positions. All remaining primes in the two products are precisely those in $E$. Thus $E$ is the gcd of the two products. Taking their gcds with $y+2$ and $y$, respectively, removes $E$ completely. The proposed inequalities would force $R(y+2)\le R(y)$ and $R(y)\le R(y+2)$, giving the same contradiction as above.

### Four tests on the reduced gap

For a positive pair $a<b$ write $g=\gcd(a,b)$ and $h=\gcd(a+1,b+1)$. Use the reduced entries

$$
u=a/g,\quad v=(a+1)/h,\quad r=b/g,\quad s=(b+1)/h,
\qquad P=uv,\quad D=(b-a)/(gh).
$$

Here $\operatorname{rad}$ includes 2. [Lean proves](Three/BeneluxReducedExact.lean) that matching supports in both positions are equivalent to all four divisibilities in the middle column below. For any $m,k\ge0$ the test in the last column is equivalent to the weighted power divisibility in the first column, even without a match.

| Original divisibility | Support test | Equivalent power test |
| --- | --- | --- |
| $b\mid ma^{k+1}$ | $\operatorname{rad}(r)\mid P+D$ | $r\mid m(P+D)^k$ |
| $b+1\mid m(a+1)^{k+1}$ | $\operatorname{rad}(s)\mid\lvert P-D\rvert$ | $s\mid m\lvert P-D\rvert^k$ |
| $a\mid mb^{k+1}$ | $\operatorname{rad}(u)\mid rs-D$ | $u\mid m(rs-D)^k$ |
| $a+1\mid m(b+1)^{k+1}$ | $\operatorname{rad}(v)\mid rs+D$ | $v\mid m(rs+D)^k$ |

These tests follow from [gcd identities](Three/BeneluxReduced.lean) such as $\gcd(r,g)=\gcd(r,P+D)$. In particular a match at the second position forces either $b+1=(a+1)^2$ and $D=1$, or $\lvert P-D\rvert\ge2$.

For the square multipliers put $W(a,b)=g/\gcd(r,g)$. If $b\mid ma^2$ and $b+1\mid m(a+1)^2$ with $m>0$, the [two-column bound](Three/BeneluxReducedCost.lean) gives

$$D^2 W(a,b) W(a+1,b+1)<m.$$

If $z\mid D$ and every prime of $z$ divides $b(b+1)$, a [bound retaining those factors](Three/BeneluxReducedFresh.lean) gives

$$
(F(a,b)z)^2\operatorname{rad}(b)\operatorname{rad}(b+1)
<m\operatorname{rad}(r)\operatorname{rad}(s).
$$

There are also [two separate criteria](Three/BeneluxReducedOne.lean) for $F(a,b)\le L$ on a Benelux pair, for any $L>0$. Either line suffices. One can take $L=\min(R(b),R(b+1))$ for the original bound.

* $b\mid ma^2$, $0<m<h$ and $mP\le u+(h-m)L$.
* $b+1\mid n(a+1)^2$, $0<n\le g$ and $nP\le v+(g+n)L$.

### Common factors of the reduced gaps

Return to a matching triple and write $g_i=\gcd(x+i,y+i)$, $H=\gcd(g_0,g_2)$ and $C=\gcd(D(x,y),D(x+1,y+1))$. The [two determinants](Three/BeneluxPairs.lean) give

$$
C g_0g_1g_2=H(y-x),\qquad E\mid C.
$$

For $p\mid C$, we have $p g_i\mid y-x$ at every position. Thus the two multiplicities of $p$ are equal at each position, possibly both zero. In particular the prime $p\ge11$ with a parity change divides the gap but cannot divide $C$.

For any $m>0$ with $y+i\mid m(x+i)^2$ at all three positions, the two determinants together give

$$
y C^2 \prod_{i=0}^2 W(x+i,y+i) < m H^2.
$$

The three individual least square multipliers are pairwise coprime. The only possible overlap would be at 2, and an even least multiplier requires a multiple of 4 in that position of the larger triple. This argument for the least multipliers and the displayed bound needs only the inclusion of the larger prime supports in the smaller ones.

The common reduced gap also tests [all three square classes](Three/BeneluxOverlapSplit.lean). Each $d_i$ is coprime to $C$ and is a square modulo $C$, including all prime powers in $C$. If any divisor of $C$ is neither 1 nor 7 modulo 8, [two different odd primes](Three/BeneluxOverlapCommon.lean) must change parity at different positions.

### Square multipliers in both directions

For one column $a,b$, write $g=\gcd(a,b)$, $u=a/g$ and $r=b/g$. Set

$$
V(a,b)=\frac{g}{\gcd(g,u)\gcd(g,r)},\qquad
M(a,b)=\frac{r}{\gcd(g,r)}.
$$

Since $u,r$ are coprime, $V$ is a positive integer. The least positive multiplier satisfying $b\mid M a^2$ is $M(a,b)$. In fact

$$abV(a,b)=M(a,b)M(b,a)g^3.$$

Write $V_i=V(x+i,y+i)$ and let $m,n>0$ satisfy $y+i\mid m(x+i)^2$ and $x+i\mid n(y+i)^2$ at all three positions. Multiplying the identities and using $C g_0g_1g_2=H(y-x)$ gives the [two-direction bound](Three/BeneluxBalance.lean)

$$x(x+1)(x+2) C^3 V_0 V_1 V_2 < mn H^3.$$

If the starts agree modulo 4, the products of the three least multipliers in the two directions are coprime. For a single multiplier $m$ used in both directions, the right side then improves to $m H^3$. The distinction matters because a factor of 2 in a least multiplier requires a multiple of 4 in the entry that divides the weighted square.

### Cancelling one prime of the centre

For a pair $a<b$, put $H_+=\gcd(F,b+2)$ and $H_-=\gcd(F,b-1)$. At a column $X,Y$ reduce $X^m/Y^n$ to $U/V$, for $m,n\ge0$ with $m+n>0$. A violation of either proposed inequality forces [the following strict inequalities](Three/BeneluxReducedOrientation.lean) for every such ratio.

| Violation | $X,Y$ | $m,n$ of like parity | $m,n$ of opposite parity |
| --- | --- | --- | --- |
| $H_+>R(b)$ | $a+1,b+1$ | $\lvert U-V\rvert>gR(b)$ | $U+V>R(b)$ |
| $H_->R(b+1)$ | $a,b$ | $\lvert U-V\rvert>hR(b+1)$ | $\lvert U-V\rvert>R(b+1)$ |

For a common prime $p$, choose $(m,n)$ by dividing $(v_p(Y),v_p(X))$ by their gcd. This cancels $p$ entirely and gives the [exact product](Three/BeneluxReducedMinors.lean)

$$
UV=\prod_{\substack{q\mid X\\q\ne p}} q^{D_q},\qquad D_q=\lvert m v_q(X)-n v_q(Y)\rvert .
$$

Let $e=1$ for like parity and $e=2$ otherwise. Applying the like-parity test to $(em,en)$ shows that [an exception requires](Three/BeneluxReducedSpread.lean) $(UV)^e>gR(b)+1$ in the first row, or $(UV)^e>hR(b+1)+1$ in the second, for **every** $p$ of that column.

Suppose the middle column $X=x+1,Y=y+1$ of a matching triple has support $\{p,q\}$. Then [Lean gives](Three/BeneluxCentreMinor.lean) $D_q>0$ and

$$
g_0\mid q^{D_q}-1,\qquad
g_2\mid q^{D_q}-(-1)^{m-n}.
$$

The second divisor therefore divides $q^{D_q}-1$ for like parity and $q^{D_q}+1$ otherwise. If $q=2$, the endpoints are odd and coprime. Each has at least two distinct prime factors, since a one-prime column would give $F=1$ on the corresponding overlap. Thus [at least four distinct primes](Three/BeneluxEvenCentre.lean) divide $2^{eD_2}-1$. The first exponent with four distinct primes is 12, since $2^{12}-1=3^2\cdot5\cdot7\cdot13$. In particular $D_2\ge12$ for like parity and $D_2\ge6$ otherwise.

### A size criterion using odd parts of gcds

Write $G(a,b)$ for the odd part of $\gcd(a,b)$, keeping all odd prime powers. Let $1<a<b$, take any integers $n,j\ge0$ with $n+j>0$, put $m=n+j+1$ and reduce both ratios to lowest terms.

$$
\frac{a^m}{b^n}=\frac UV,\qquad \frac{(a+1)^m}{(b+1)^n}=\frac WZ.
$$

Define the two integers

$$
P_{n,j}=UZ-2^j WV+(-2)^j VZ,\qquad
Q_{n,j}=WV-2^j UZ-2^j VZ.
$$

The [two congruences](Three/BeneluxReducedSquare.lean) hold even without a support assumption. They include the earlier exterior products $H_+,H_-$, since $H_+$ divides $G(a+2,b+2)$ and $H_-$ divides $G(a-1,b-1)$.

$$
G(a+2,b+2)^2\mid P_{n,j},\qquad G(a-1,b-1)^2\mid Q_{n,j}.
$$

**It suffices to find two small values for every Benelux pair with $1<a<b$ and $6\mid b-a$.** The orders may be chosen independently for the two inequalities.

$$
\exists n,j\ge0,\quad n+j>0,\quad |P_{n,j}|\le G(a,b)^2,
$$

$$
\exists n',j'\ge0,\quad n'+j'>0,\quad |Q_{n',j'}|\le G(a+1,b+1)^2.
$$

The [implication](Three/BeneluxExterior.lean) is verified. **Existence of these orders is open.** In a matching triple, the odd parts $G(x,y)$ and $G(x+2,y+2)$ are unequal. Each is divisible by the odd radical of its entry. They are coprime because any common divisor divides 2. If the right one is larger, the upper form on the left pair must exceed its target in absolute value for every choice of orders. If the left one is larger, the lower form on the right pair must do so. The proof needs both forms to be nonzero in a matching triple.

* [The lower form is strictly negative](Three/BeneluxHolder.lean). The two-term Hölder inequality gives $(a+1)^m/(b+1)^n < 2^j(a^m/b^n+1)$. Strictness comes from $a<b$ if $n>0$ or $a>1$ if $j>0$.
* When $j=0$, the upper form equals the negative of the lower form. When $j>0$, [a zero of the upper form](Three/BeneluxUpperForm.lean) would force $b^n\mid a^m$ and $a^m/b^n<2$, hence $a^m=b^n$. The dependent-pair theorem gives $b+1=(a+1)^2$, impossible for the middle column of a matching triple.

For the [first choice of orders](Three/BeneluxFirstForms.lean), $(n,j)=(1,0)$, clearing denominators gives

$$
P_{1,0}=-Q_{1,0}=\frac{(b-a)^2}{\gcd(a^2,b)\gcd((a+1)^2,b+1)}.
$$

For $(a,b)=(75,1215)$, Lean checks $P_{1,0}=95$, $Q_{1,0}=-95$ and the two odd parts are 15 and 19. Thus both tests pass, since $95\le15^2$ and $95\le19^2$.

### A single inequality at the first orders

Set $S(a,b)=P_{1,0}$, $g=\gcd(a,b)$ and $h=\gcd(a+1,b+1)$. The following **open inequality** for all Benelux pairs with $1<a<b$ and $6\mid b-a$ would [prove the three-term conjecture](Three/BeneluxFirstReduction.lean).

$$
17(b-a)^2\le 18\min(g,h)^2\gcd(a^2,b)\gcd((a+1)^2,b+1).
$$

Equivalently, $17 S(a,b)\le 18\min(g,h)^2$. This test fixes both orders and allows the full gcds. The earlier test allows arbitrary orders and uses only the odd parts.

To see why the factor $18/17$ works, take a hypothetical matching triple starting at $0<x<y$ and put $g_i=\gcd(x+i,y+i)$. Lean proves the [product bound](Three/BeneluxFirstProduct.lean)

$$
S(x,y)S(x+1,y+1)\ge \frac98(g_0g_2)^2.
$$

Since $(18/17)^2<9/8$, at least one of the two overlapping pairs must violate the proposed inequality.

The proof uses $D(a,b)=(b-a)/(gh)$ and $J(a,b)=g/\gcd(g,b/g)$. The [exact formula](Three/BeneluxFirstExact.lean) is $S(a,b)=D(a,b)^2J(a,b)J(a+1,b+1)$. Write $J_i=J(x+i,y+i)$, $C=\gcd(D(x,y),D(x+1,y+1))$ and $H=\gcd(g_0,g_2)$. Then

$$
H^4 S(x,y)S(x+1,y+1)=(g_0g_2)^2 C^4 J_1^2 J_0 J_2.
$$

Here $H\mid 2$. If $C=1$ then [the middle factor exceeds one](Three/BeneluxMiddleExact.lean). When $H=2$, that factor is odd and $J_0 J_2\ge 2$. These facts yield the factor $9/8$ even when both endpoints are even.

There is a further [restriction on the centers](Three/BeneluxMiddleHeight.lean). With $X=x+1$, $Y=y+1$, every positive integer $M$ with $X^2\mid YM$ satisfies

$$
X<C^2M^3.
$$

In particular $X^2\mid Y$ forces $X<C^2$. One can always take the least possible multiplier $M=X^2/\gcd(X^2,Y)$.

### A relaxed size criterion on a finite interval

For a column $X,Y$ define

$$
M(X,Y)=\frac{X^2}{\gcd(X^2,Y)},\qquad
A(X,Y)=1+\left\lfloor\frac{X}{M(X,Y)^3}\right\rfloor.
$$

The coefficient $c(t)$ is $17$ for odd $t$, $6$ for $4\mid t$ and $3$ for $t\equiv2\pmod4$. Set $g=\gcd(a,b)$, $h=\gcd(a+1,b+1)$ and $D=(b-a)/(gh)$.

**The remaining inequality is open.** For Benelux pairs with $1<a<b$ and $6\mid b-a$, it [suffices](Three/BeneluxAllowance.lean) to prove

$$
17D^2\le\min\bigl(c(b)g^2 A(a+1,b+1),\ c(b+1)h^2 A(a,b)\bigr).
$$

[Every pair passing the first inequality passes this one](Three/BeneluxAllowanceFirst.lean). The factor $A$ can be large. For instance $X^2\mid Y$ gives $A(X,Y)=X+1$. At $(75,1215)$ one gets $D=1$, $g=15$, $h=76$ and both $A$ values equal to $1$. The inequality reads $17\le\min(3825,34656)$.

**Why it suffices.** For a matching triple with starts $x<y$ the two tests use the same middle factor $A=A(x+1,y+1)$. The center estimate gives $A\le C^2$. The two reduced gaps are $g_2 C/H$ and $g_0 C/H$. Applying the first term of the minimum on the left overlap and the second on the right gives

$$
17g_2^2\le c(y)g_0^2 H^2,\qquad
17g_0^2\le c(y+2)g_2^2 H^2.
$$

If $y$ is odd, $H=1$ and the inequalities force $g_0=g_2$. This contradicts the inequality of their odd parts. If $y$ is even, the coefficients are $3$ and $6$ in some order. Multiplying the bounds is impossible because $3\cdot6\cdot2^4=288<289=17^2$.

**Which pairs still need checking.** The combined theorem [size_interval](../Interval.lean) uses the existing bounds on the starts of a matching triple. It is enough to prove the inequality for pairs satisfying all the following conditions in addition to the support and gap hypotheses above.

* $2^{56}< b < 2^{2^{214723}}$.
* $\min(g,h)<3D$ and $b+1\ne(a+1)^2$.
* At least one of $b\mid a^3$ and $b+1\mid(a+1)^3$ fails.
* If $a\mid b$ and $a+1\mid b+1$, then both $b\nmid a^4$ and $b+1\nmid(a+1)^4$.

The [pair restrictions](Three/BeneluxAllowanceCases.lean) also exclude equal positive powers in either column. The interval condition uses the fact that the larger pair entry is either $y$ or $y+1$. It bounds the cases needed for the three-term implication. It does not assert the pair inequality outside that interval.

**A separate large-height theorem for the inequality itself.** Write $T=2^{2^{2^{152}}}$. For any positive integer $K$, the [scaled radical estimate](Benelux/Allowance.lean) gives

$$
K^{4107}<b,\quad (KT)^{37}\le b^{31}
\quad\Longrightarrow\quad
KD<\min\bigl(\operatorname{rad}(b),\operatorname{rad}(b+1)\bigr).
$$

These radicals include $2$. Taking $K=3$ proves the relaxed inequality for every Benelux pair with $(3T)^{37}\le b^{31}$. Indeed each radical divides its column gcd, each coefficient is at least $3$ and $3\cdot3^2>17$. This uses the original Project 11 estimate. The combined theorem above uses the much smaller upper bound for triples and the separate lower-bound proof.

### Sharpening the test with a cubic gcd

The [sharper interval theorem](../Interval.lean) is `refined_size_interval`. It has exactly the same filters and allows a larger right-hand side. Compute

$$
B(X,Y)=\frac{Y-X}{\gcd(Y-X,X^3-X)},\qquad
A_*(X,Y)=
\begin{cases}
B^2 & A\le B^2,\\
\max(A,4B^2) & A>B^2.
\end{cases}
$$

Here $A$ and $B$ are evaluated at the same column. The **open test** becomes

$$
17D^2\le\min\bigl(c(b)g^2 A_*(a+1,b+1),\ c(b+1)h^2 A_*(a,b)\bigr).
$$

For example, take the single column $X=6$, $Y=96$. Here $M=3$ and $A=1$. But $\gcd(90,210)=30$ gives $B=3$ and $A_*=9$. The example illustrates the change to the multiplier. The neighboring entries do not form a matching triple.

**Why the cubic gcd works.** With $X=x+1$, $Y=y+1$ the identity $X^3-X=x(x+1)(x+2)$ captures all three entries. Even without matching prime supports, [Lean proves](Three/BeneluxResidual.lean) that $B\mid C$ and $C\mid HB$ whenever $x<y$. Indeed, the gcd in the denominator is divisible by each of $g_0g_1$ and $g_1g_2$, and itself divides $g_0g_1g_2$. Since $H\mid2$, the only possibilities are $C=B$ and $C=2B$.

In fact, for any $1<X<Y$ the [exact classification](Three/BeneluxExactGap.lean) is

$$
A>B^2\iff A_*>B^2\iff Y=X^2\ \text{or}\ Y=X^3\ \text{or}\ Y^3=X^5.
$$

Outside those families, every $M>0$ with $X^2\mid YM$ satisfies $X<B^2 M^3$. For a two-term match with $b+1\ne(a+1)^2$, [neither column has equal positive powers](Three/BeneluxDependent.lean), so both multipliers in the sharper interval theorem are simply $B^2$.

The exact common gap for $X=x+1$, $Y=y+1$ and $x<y$ is

$$
C=\frac{Y-X}{\gcd\bigl(Y-X,(X^3-X)/\gcd(X-1,2)\bigr)}.
$$

The second input to the gcd is the lcm of $x(x+1)$ and $(x+1)(x+2)$. For $0<x<y$, the larger value $C=2B$ occurs exactly when $x$ is even and the powers of two dividing each endpoint stay the same, meaning $v_2(x)=v_2(y)$ and $v_2(x+2)=v_2(y+2)$. This holds without any prime-support hypotheses.

### Comparing ordinary gcds

The [score criterion](Three/BeneluxScore.lean) uses only gcds and divisibility by four. Write

$$
Q(s,t)=w(t)\gcd(s,t)^4,\qquad
w(t)=\begin{cases}2&4\mid t,\\1&4\nmid t.\end{cases}
$$

For the same filters and interval as above, [score_interval](../Interval.lean) reduces the three-term problem to the following **open comparisons** on two-term matches.

$$
Q(a+2,b+2)\le Q(a,b),\qquad Q(a-1,b-1)\le Q(a+1,b+1).
$$

In a matching triple, the first comparison on the left pair and the second on the right pair would force the endpoint scores to tie. A factor of two cannot be the ratio of two positive fourth powers. A tie would therefore make the endpoint gcds equal, contradicting the difference of their odd parts.

[Every match passing the cubic test passes both comparisons](Three/BeneluxScoreTest.lean). For example, the first bound gives $17 g_2^2\le c(y)g_0^2 H^2$ in the nonsquare case. Squaring gives the first comparison since $2\cdot12^2\le17^2$ and $24^2\le2\cdot17^2$. The proof treats $b+1=(a+1)^2$ directly.

### Further restrictions on the gcd comparisons

The [filtered_score_interval](../Interval.lean) theorem keeps the interval $2^{56}<b<2^{2^{214723}}$, the condition $6\mid b-a$, the nonsquare condition and the exclusion of simultaneous cubes. A [failed comparison](Three/BeneluxScoreFilter.lean) requires

$$
4\le D,\qquad \min(g,h)^4<32D^4,\qquad
(a\mid b\Rightarrow b+1\nmid(a+1)^4),\qquad
(a+1\mid b+1\Rightarrow b\nmid a^4).
$$

Indeed the exterior gcd is at most $2D$, and doubling its fourth power gives $32D^4$. Both interior gcds have at least two distinct prime factors. Thus each equals 6 or is at least 10. If $D\le3$, a failure would force both gcds in the comparison to equal 6, impossible at distance two.

There are [exact tests at a dividing column](Three/BeneluxScoreDivides.lean).

* If $a\mid b$, the first comparison fails exactly when $a+2\mid b+2$ and $4\nmid b$.
* If $a+1\mid b+1$, the second fails exactly when $a-1\mid b-1$, $4\mid a-1$, $4\mid b-1$ and $a\ge13$.

Consequently, if both interior entries divide their partners and this pair witnesses failure in a matching triple, all three entries divide. Only in this case does the interval theorem impose the following extra filter. At least one of the two choices $(x,y)=(a,b)$ and $(x,y)=(a-1,b-1)$ must satisfy [DividingCandidate](Three/BeneluxDividing.lean). Write $X=x+1$. The filter requires all of the following.

1. There is an integer $s\ge1154$ with $2(y-x)=s x(x+1)(x+2)$.
2. There are a squarefree divisor $1<d<s+1$ of $s+1$ and a prime $q\mid s+1$ with $\gcd(d,X)=1$, $q\nmid Xd$ and $2dz^2\equiv2\pmod{sXq}$ for some $z$.
3. Three distinct squarefree integers $a_0,a_1,a_2$ pass the congruence $2a_i z_i^2\equiv2\pmod s$ for suitable $z_i$. Both $a_0,a_2$ divide $s+1$ and are coprime to each other. The middle one $a_1$ divides both $s-2$ and $X$.
4. The equalities $y=xu^2$ and $y+2=(x+2)v^2$ cannot both hold for integers $u,v$.
5. The [cross congruences](Three/BeneluxScoreClasses.lean) require $2a_i z^2\equiv2\pmod X$ for each endpoint class $a_i$, with separate witnesses $z$. The middle class passes the same test modulo each endpoint class. For odd $s$ the middle class is 1 modulo 4.
6. The number $s+1$ has at least three distinct prime factors. No $s=2(1+p^j)$ with $p$ prime is possible.
7. The larger entries must fail all three power divisibilities in the [next set of restrictions](#when-all-three-entries-divide).

For a fixed pair the two possible multipliers are $2D/(a+2)$ and $2D/(a-1)$. This filter is a necessary condition on a pair witnessing a triple. It does not require that every individual pair failing a comparison extend to a triple.

### Why the multiplier is at least 218

Suppose $1<x<y$ form a matching triple and $x+i\mid y+i$ at every position. Set $X=x+1$, $Y=y+1$, $H=\gcd(x,2)$ and let $C$ be the common reduced gap. The [center identity](Three/BeneluxScoreFrame.lean) gives $s=2C/H$. The two [endpoint quotients](Three/BeneluxScorePrimes.lean) $U=y/x$ and $W=(y+2)/(x+2)$ are coprime integers greater than one. Every prime of $UW$ divides $s+1$ and is absent from $X$.

Meanwhile, some prime $p\mid X$ satisfies $v_p(Y)>4v_p(X)$ and $v_p(|C-H|)=2v_p(X)$. For odd $x$, a [separate descent](Three/BeneluxEdgeNineteen.lean) gives $C\ge19$. Combining these restrictions with the center equation [excludes $s<51$](Three/BeneluxEdgeSieve.lean) and [leaves only two cases below 101](Three/BeneluxEdgeSieveNext.lean).

| Multiplier | Required divisor of $X$ | Why $U,W$ are squares |
| ---: | --- | --- |
| 51 | 7 | [Only 2 and 13 can divide $UW$](Three/BeneluxScoreParity.lean). The two quotients are coprime, and the congruences modulo 7 and 13 force even exponents. |
| 77 | 5 | [The squarefree parts divide 78](Three/BeneluxScoreSeventy.lean). Testing the eight divisors modulo 5, 7 and 11 leaves only 1. |

To finish, write $U=u^2$, $W=v^2$ and $d=(u-v)^2$. Then $U-W=sX$ and $U+W=2+sX^2$, so

$$
(2d-s)sX^2=d(d-4).
$$

For $s\ge9$ the [square estimate](Three/BeneluxScoreSquares.lean) gives $4<d<s$. Then $2d-s$ is a positive integer, so $sX^2< s^2$. In each surviving case the congruences give $s\le X^2$, a contradiction. The earlier [Pell theorem](Three/BeneluxOverlapPair.lean) also rules out two square quotients in a matching triple, without a size condition. The square estimate above does not require matching prime supports. This proves the first cutoff of 101.

**The residue tests.** The [Pell obstruction](Three/BeneluxScoreResidue.lean) ensures that at least one of $U,W$ is nonsquare. Take its squarefree part $d$ and a prime $q$ of the other quotient. For example, when $U=dz^2$ we have

$$
2dz^2=2+s(x+1)(x+2),\qquad q\mid x+2.
$$

This gives the second filter above. [Keeping the prime from the opposite endpoint](Three/BeneluxScoreOpposite.lean) strengthens the modulus from $sX$ to $sXq$.

The [three squarefree parts](Three/BeneluxScoreClasses.lean) of $U,Y/X,W$ give the third filter. They are distinct by the Pell theorem. The center identity $2(Y/X)+s-2=sX^2$ puts the center primes in $s-2$. In particular these conditions apply to arbitrarily large multipliers.

| Range | Verified exclusion |
| --- | --- |
| 101 through 121 | [Prime and valuation conditions](Three/BeneluxEdgeResidue.lean) leave 101 and 119. In both cases $3\mid X$, and the required square does not exist modulo 3, 7 or 101. |
| 122 | [The two endpoint primes](Three/BeneluxScoreOpposite.lean) must be 3 and 41. Neither is a square modulo the other. |
| 123 | [Reduction modulo 3](Three/BeneluxScoreClasses.lean) leaves only the classes 1 and 31 for three distinct squarefree parts. |
| 124 through 217 | A [kernel-checked finite sieve](Three/BeneluxEdgeRangeNext.lean) tests divisors of $s+1$ against the center prime $p$ and the opposite prime $q$. Since $p^2\mid s-2$, only $p\le13$ need be considered. Only 170 and 171 survive. |
| 170 and 171 | [Three distinct classes are impossible](Three/BeneluxScoreConsecutive.lean). For 170 only 1 and 19 survive, and for 171 only 1 and 43 survive. |

Thus [dividing_gap](Three/BeneluxScoreGap.lean) gives $y-x\ge109x(x+1)(x+2)$ whenever all three smaller entries divide. The next argument uses this initial bound to rule out equality and extend the range.

### When all three entries divide

Suppose $x<y$ have equal prime supports at each position and $x+i\mid y+i$ for $i=0,1,2$. The theorem [dividing_interval](../Interval.lean) proves $x\ge1000$, the previously proved size bounds on $y$ and a stronger gap bound

$$
2(y-x)=s x(x+1)(x+2),\qquad s\ge1155.
$$

The theorem `cubic_gap` in [BeneluxDividing.lean](Three/BeneluxDividing.lean) gives the earlier lower bound $y-x\ge577x(x+1)(x+2)$ for a dividing triple. A complete exclusion of this case remains open.

The [combined proof](../Match/README.md) now excludes $Y\mid X^9$
entirely, with $X=x+1$ and $Y=y+1$. In fact $Y^3\nmid X^{29}$,
and [some prime of $X$](../Match/Ten.lean) has a valuation ratio of at least ten. If the maximum equals ten, then $X<2^{47}$ and [the prime powers attaining equality](../Match/TenDefect.lean) all divide a common integer at most 23,170.
[Counting all primes with tenfold growth](../Match/README.md#how-much-of-the-center-grows-tenfold)
gives a restriction even when no upper bound on the individual ratios is assumed.
For $P$ the product of their full prime powers in $X$ and $E=Y/\gcd(Y,X^{10})$,
we have $P^5<2^{59}X$ and $X^8<2^{1080}E^{13}$.
The [concentration bounds](../Match/README.md#concentration-at-one-prime)
count pairs where one prime accounts for most of $E$. They also give
explicit candidates for the larger partner and force a prime of $E$
different from $p$ when $X$ has a sufficiently small residue up to
sign and denominator modulo a large power of $p$.
For $X=p^a(t p^k\pm1)$ with $p$ prime, $a\ge1$ and $t<2^{125}$,
[the cutoff for another prime](../Match/ExcessNear.lean) is $2^{392}$.
For $t<2^{55}$ the [stronger cutoff](../Match/StrictNear.lean) is $2^{217}$,
and at $2^{235}$ the part of $E$ away from $p$ is at least 52.
For arbitrary centers $X\ge2^{285}$ some prime has
[ratio greater than thirteen](../Match/ThirteenJump.lean). At $X\ge2^{327}$
[another prime occurs exactly once in both centers](../Match/MixedThreshold.lean).

For $X=p^a q^m$ with distinct primes and positive exponents,
[at least one prime exceeds 255](../Match/TwoSmall.lean).
The [two-prime exclusion](../Match/TwoDistance.lean) rules out
$q^m=t p^k\pm c$ whenever $k\ge1$ and $t,c$ are positive odd integers
with $tc\le15$, in either order of the primes. See the
[finite checks](../Match/README.md#testing-two-prime-centers-by-remainders).
For $p<q$ and $X\ge2^{40}$ there is at most
[one larger partner](../Match/PrimeQuotient.lean). We must have
$m=1$, $q>2^{20}$ and $Y=Xp^j$. More generally, at any size,
[$Y/X=p^j$ forces a prime other than $p$](../Match/README.md#prime-power-quotients)
to occur exactly once in each center.
For $X\ge2^{200}$ [we have](../Match/TwoStructure.lean)
$q>2^{48}s$ and $2j\mid\gcd(\varphi(x),\varphi(x+2))$.
Then [every positive $k$ with $p^{2k}\equiv1\bmod q$](Three/BeneluxConcentrationOrbit.lean)
satisfies $k>j$ and $2p^k>X^2q$.
A [separate count](../Match/README.md#counting-all-dividing-pairs) limits
the number of pairs below any given center cutoff without assumptions on
the distribution of the excess.

The sections below develop the arithmetic independently of the spectral
comparison. The conditional results under $Y\mid X^9$ describe steps
toward the contradiction. For the sharper bounds and their separate
verification, see [the matching-triple guide](../Match/README.md#verification).

The [mixed exponent bound](Three/BeneluxTurnMixed.lean) rules out

$$
y\mid x^{22},\qquad y+1\mid(x+1)^9,\qquad y+2\mid(x+2)^{22}
$$

holding together. Thus either some prime exponent at the center increases by a factor greater than 9, or one at an endpoint increases by a factor greater than 22. This strengthens the [earlier result for three ninth powers](#excluding-three-simultaneous-ninth-powers). Both statements apply to every size and both parities of $s$.

The [two endpoint tests](Three/BeneluxEndpointSeven.lean) and the [center test](#the-eighth-power-at-the-center) give

$$
y\nmid x^7,\qquad y+1\nmid(x+1)^8,\qquad y+2\nmid(x+2)^7.
$$

Since the prime supports agree, at each endpoint there must be a prime whose exponent increases by a factor greater than seven. At least one endpoint has a [ratio above eleven](#eleventh-powers-at-the-two-endpoints). At the center [some exponent increases by a factor greater than $61/7$](#the-center-exponent-ratio). The [earlier seventh-power argument](Three/BeneluxCenterSeven.lean) is shorter. If $Y\mid X^7$, then $V=Y/X$ and $B=X^7/Y$ satisfy $VB=(1+T)^3$ with $T=X^2-1$. The identity $2V=2+sT$ gives $2B=2+tT$. Comparing coefficients modulo $T$ bounds $t$ by 8. The gcd of $B$ and $X^2$ then rules out the remaining cases, using the known exclusion of equal powers.

For the endpoints put $h=1$ on the left and $h=-1$ on the right. If the larger endpoint divides $(X-h)^6$ with cofactor $B$, then $4(X-h)^5=2B(2+sX(X+h))$. The [first reduction](Three/BeneluxQuotCarry.lean) gives $2B=62X-2h+tX(X+h)$. For $t<0$ this bounds $X$ by 63. For $t>0$ a second reduction gives $1\le t(4X-28h-st)\le300$ and a quadratic in $X$. After excluding $B=1$ and $B=X-h$ by the [earlier power tests](Three/BeneluxEndpointFive.lean), two finite checks leave only $t=0$. Then $B=31X-h$ divides $30^5$. The [remaining divisors](Three/BeneluxQuotThirty.lean) give no match.

The [center prime](Three/BeneluxRecipCentre.lean) with this increase has $X=p^e T$ with $p\nmid T$ and $s-2=p^{2e}A$ with $A\equiv2T^2\pmod{p^{2e}}$. If $p=2$, then $e\ge3$ and $A\equiv2\pmod{16}$. In particular, if $s-2$ is a square then [some prime dividing both its square root and $X$](Three/BeneluxRecipSplit.lean) is $1$ or $7$ modulo 8.

A [negative Pell equation](Three/BeneluxRecipPell.lean) excludes [every $s=2(1+p^j)$](Three/BeneluxRecipPower.lean) for a prime $p$. In that case $V+p^j=(p^j+1)X^2$, and $V$ must be a power of $p$. Congruences force $V$ and $p^j$ to be squares, with $p^j\mid X^2$. The Pell argument then forces $Y=X^5$, contradicting multiplicative independence of the centers.

In fact, for every even $s=2(N+1)$, $V$ and $N$ are multiplicatively independent. For $N,X>1$ the [center equation](Three/BeneluxCenterDependence.lean) $V+N=(N+1)X^2$ has a dependent solution exactly when $N=X^2$ and $V=X^4$. This classification uses no hypotheses on neighboring entries. Matching triples exclude that solution.

The three quotients $U,V,W$ and $s+1$ are [multiplicatively independent](Three/BeneluxQuotRank.lean). In particular, $s+1$ must have [at least three distinct prime factors](Three/BeneluxQuotThree.lean). With only two primes, $U$ and $W$ would be powers of these primes separately. Their congruences modulo $s$ would force a common exponent at least four. [Spacing of powers](Three/BeneluxQuotSplit.lean) bounds that common exponent by three in this case.

Combining these tests gives [a stronger bound](Three/BeneluxQuotBound.lean) of $s\ge531$. The [finite check](Three/BeneluxQuotRange.lean) from 218 through 530 leaves 398 and 443. For [398](Three/BeneluxRecipPeriod.lean) the endpoints must use 7 and 19 separately. For [443](Three/BeneluxRecipThree.lean) the corresponding bases are 2 and 37. The orders modulo the multiplier force both endpoint exponents to be multiples of 9 or both to be multiples of 13, respectively. Either conclusion contradicts the spacing bound.

### Seventh powers at each endpoint

In either orientation the [cofactor argument](Three/BeneluxEdgeSeventh.lean) starts with $u=X$ or $u=-X$ and

$$
2(u-1)^6=(2+s u(u+1))B,\qquad 2B=2-126u+t u(u+1).
$$

Here $B$ is the quotient of the smaller endpoint's seventh power by the larger endpoint. For positive $t$ put $D=st-4u^2+32u-120$, $F=126s-288-D(u+1)$ and $G=63F-D$. Then
$Fu=2s+2t-228$ and $G(u+1)=64F+126t-14076$. When $G=0$, [four discriminants](Three/BeneluxEdgeZero.lean) lie strictly between squares. Otherwise the [product bounds](Three/BeneluxEdgeRanges.lean) reduce the search to $|FD|\le3000$, $|FG|\le3500$ or $t|G|\le3500$.

The [exact quadratic checks](Three/BeneluxEdgePairs.lean) leave $t=62$, which makes the larger endpoint divide the sixth power, or $(u,s)=(-1007,1623)$, which introduces the prime 5 on the left. For $t=0$ the only possible orientation gives $B=63x+64$. Since $B\mid(x+2)^6$ and $\gcd(B,x+2)\mid62$, one can [test all 49 divisors](Three/BeneluxEdgeExceptional.lean) of $62^6$. At $x=14087359$ the gap test passes but the larger left endpoint introduces the prime 1493.

### Eleventh powers at the two endpoints

The [unconditional endpoint theorem](Three/BeneluxEndpointEleven.lean) for the all-dividing case gives

$$
y\nmid x^{11}\quad\text{or}\quad y+2\nmid(x+2)^{11}.
$$

To see why, write $U=y/x$ and $W=(y+2)/(x+2)$. At $z=X$ take $R=U$, and at $z=-X$ take $R=W$. In either case $2R=2+s z(z+1)$. If both eleventh powers suffice then $R\mid(z-1)^{10}$. Put $Z=X^2$ and $Q=4+4sZ+s^2 Z(Z-1)=4UW$.

Each of twelve polynomials has an [integer identity](Three/BeneluxEndsCube0.lean) of the form

$$
P(z^2,s)=64\sum_{j=0}^3 R^j (z-1)^{10(3-j)} A_j(z,s).
$$

Applying the identity at both signs gives [divisibility by $Q^3$](Three/BeneluxEndsCubeBase.lean), since $U$ and $W$ are coprime. The [twelve intervals](Three/BeneluxEndsCube.lean) cover $s\ge1155$ for $X\ge65536$. On each interval the corresponding polynomial satisfies $0<P<Q^3$. For a [sample interval](Three/BeneluxEndsCube4Range.lean), multiply both inequalities by a common denominator to write $s$ as a weighted average of the boundaries. Expanding in the two nonnegative weights and $X-65536$ proves the signs. The coefficient search used lattice reduction. The Lean proofs check the identities and signs directly.

It remains to test $1001\le X<65536$. The center [1023](Three/BeneluxEndsException.lean) has only three distinct primes across its two endpoints. For the other 64,534 centers the [finite test](Three/BeneluxElevenScan.lean) chooses one endpoint $n$ and checks that no divisor $R>1$ of $n^{10}$ is congruent to 1 modulo $X(2X-n)/2$. If $n\equiv2\bmod4$ then this modulus is even, so the test can halve $n$ when factoring the base. The [proof of the test](Three/BeneluxElevenSound.lean) splits off a prime power, compares residues using a bit table, and falls back to exact divisibility on any collision. The [twelve pages](Three/BeneluxElevenCoverage.lean) reduce in the Lean kernel. Run `python3 -I benelux-search/eleven_choices.py` from `three/` to reproduce all choices by direct divisor enumeration.

### Tenth powers at the two endpoints

Without any power bound on the center, the [endpoint theorem](Three/BeneluxEndsTen.lean) proves

$$
y\nmid x^{10}\quad\text{or}\quad y+2\nmid(x+2)^{10}.
$$

Equivalently, at some $i\in\{0,2\}$ there is a prime $p\mid x+i$ with
$v_p(y+i)>10v_p(x+i)$. This earlier argument uses polynomials of lower degree.

Put $U=y/x$, $V=Y/X$, $W=(y+2)/(x+2)$, with $X=x+1$ and $Y=y+1$. Suppose both tenth powers suffice. The gap formula gives

$$
2U=2+sX(X+1),\qquad 2W=2+sX(X-1),\qquad
U\mid(X-1)^9,\quad W\mid(X+1)^9.
$$

**Using both signs.** Set $Z=X^2$ and $Q=4UW=4+4sZ+s^2Z(Z-1)$. To get a numerator $P(Z,s)$ divisible by $Q$, find polynomials $a,b$ with integer coefficients such that

$$
P(z^2,s)=2(2+sz(z+1))a(z,s)+4(z-1)^9b(z,s).
$$

Evaluating at $X$ gives divisibility by $4U$ and evaluating at $-X$ gives divisibility by $4W$. Since $U$ and $W$ are coprime, $Q$ divides $P$. The [four polynomial identities](Three/BeneluxEndsCertificates.lean) give integer quotients $S,J,C,H$ in this way. Subtracting $281H$ from $C$ cancels the cubic term in $Z$. In particular $B=C-281H$ satisfies

$$
\begin{aligned}
BQ={}&143712+15904Z+32Z^2\\
     &+s(-81440+100672Z+9152Z^2)\\
     &+s^2(856-109592Z)+s^3(48+22480Z).
\end{aligned}
$$

**Using the center.** Since $V>X^2$ and $Y$ has the same prime factors as $X$, some prime $p\mid X$ has $v_p(V)>2v_p(X)$. Thus $p^2$ divides both $Z$ and $s-2$ by $2V=2+s(Z-1)$. Reducing the equations for $H,J,B$ at $(Z,s)=(0,2)$ gives $H\ne0$ and, for positive $J,B$, the bounds $J\ge6$ and $B\ge3$. The proofs include [the case $p=2$](Three/BeneluxEndsCenter.lean) and [the odd-prime checks](Three/BeneluxEndsCongruence.lean).

**Bounding the search.** The [first two quotients](Three/BeneluxEndsCeiling.lean) give $s<3520Z$. Indeed, in the opposite range $J=0$ and $-511<S<-510$. The residue bound on $J$ improves this to $s<600Z$. For $s\ge8000000$ and $Z\ge10^8$, the [cubic comparisons](Three/BeneluxEndsCubic.lean) give $s<4X$. One key step rules out $C=0$ by showing it would force $2.17s<Z<2.2s$ and then [a contradiction](Three/BeneluxEndsZero.lean) $36<-H<37$.

If $X\ge32000$, the [size estimates](Three/BeneluxEndsFinite.lean) force $s<4000$. For $1155\le s\le4000$, the quadratic equation for $Z$ above would have a square discriminant. The inequalities $9152<sB<9552$ reduce this to [804 checked discriminants](Three/BeneluxEndsLow.lean). This leaves

$$
1000\le X<32000,\qquad Y<2^{71}.
$$

**Checking the remaining centers.** For each $X$ a bit picks the endpoint with the cheaper divisor test. For example, on the left we need a divisor $U$ of $(X-1)^9$ with $1<U<2^{71}$ and $2U\equiv2\pmod{X(X+1)}$. When $X-1\equiv2\pmod4$, the gap formula forces $U$ odd and we can use $((X-1)/2)^9$. The same argument applies on the right. The [scan](Three/BeneluxEndsScan.lean) uses trial division and tests prime powers. Its [soundness proof](Three/BeneluxEndsSound.lean) works for either choice of endpoint. Lean checks [all 31,000 choices](Three/BeneluxEndsChecked.lean) and the [reduction](Three/BeneluxEndsReduction.lean) proves the contradiction.

To reproduce all 310 masks and independently test the 7,462,210 selected divisors, run this command from the `three` directory.

```sh
python3 -B benelux-search/endpoint_choices.py --audit
```

Two earlier arguments give intermediate results for [eighth powers](Three/BeneluxEndsEight.lean) and [ninth powers](Three/BeneluxEndsNine.lean). In the latter proof, the [cancellation](Three/BeneluxEndsNarrow.lean) forces an integer strictly between 266 and 267 using the lower bound $2^{56}<y$. The tenth-power proof only needs the lower bound on $x$ and the gap constraints that follow from the triple itself.

### The eighth power at the center

Put $X=x+1$, $Y=y+1$, $V=Y/X$ and $T=X^2-1$. The [eighth-power obstruction](Three/BeneluxCenterEight.lean) needs only $X\ge1000$, $2(Y-X)=sXT$, $s\ge74$ and $Y\ne X^5,X^7$. In a dividing triple the size and gap bounds give the inequalities, and multiplicative independence excludes both equalities.

Suppose $Y\mid X^8$. Then $C=X(X^8/Y)$ satisfies $VC=X^8$. Since $2V=2+sT$ and $X^8=(1+T)^4$, we have $2C=2+tT$ for an integer $t$. Now $X\mid C$ gives $t=2+Xv$. Here $v>0$ since $v=0$ gives $Y=X^7$. Setting $u=s-2$ gives

$$
(uT+2X^2)(XvT+2X^2)=4X^8.
$$

The [integer identities](Three/BeneluxEightIdentity.lean) give $X\mid uv$. For $A=4X^2-uv/X$ they yield

$$
AT=2(u+Xv)-8X^2,\qquad A(Tu+2X^2)=2(u-2X^2)^2,\qquad 0<8A<X^2.
$$

Write $r=(A+8)X-2v$ and $b=(A+8)u+2A-8X^2-8$. Then $rX=2u+A$, $ru=X(b+8)$ and $bT=2(u-2)^2-2A$. Thus $b\ge0$. [Equality](Three/BeneluxEightZero.lean) would give $8X^2=u(u^2-2u+4)$, so $u=2z$ and $X^2=z(z^2-z+1)$. The factors are coprime and the second lies strictly between consecutive squares.

The [last reduction](Three/BeneluxEightDescent.lean) sets $j=r^2-16-2b$ and $k=A(A+8)-j$. Both are positive since $jX=Ar$ and $kX=2Av$. They satisfy

$$
(jk-16A^2)X^2=A^2(k-4A).
$$

If either index is below 16, then $A\le120$. With both at least 16, $j=16$ forces $(A-2)(2A+12-r^2)=8$, impossible for $X\ge1000$. Otherwise $0<b(j-16)<128$, $A\ge1000$ and

$$
(128-b(j-16))A^2+(8+b)j^2=(2j^2+64j+8bj)A.
$$

The [finite checks](Three/BeneluxEightTables.lean) exclude the small indices and the remaining quadratic equations. These bounds on auxiliary integers apply to arbitrarily large $X$.

**What remains at the ninth power.** If $Y\mid X^9$ and $X^2\mid Y$, the [complementary argument](Three/BeneluxCenterNine.lean) applies the eighth-power result to $Y'=X^{10}/Y$. Indeed $Y'\mid X^8$, and $D=Y'/X$ satisfies $2D=2+tT$. Since $D\mid X^8$, we have $D\mid\gcd(D,X^2)^4$. The gcd divides $t-2$ for $t\ge2$, and $D=1,X^2$ are excluded. This forces $t\ge74$ by $X\ge1000$. Thus $Y\mid X^9$ can survive only with [two distinct primes](Three/BeneluxCenterProfile.lean) $p,q\mid X$ satisfying $v_p(Y)>8v_p(X)$ and $v_q(Y)<2v_q(X)$.

### A two-sided bound in the ninth-power case

Assume $Y\mid X^9$. For either parity of $s$, the [fifteenth-power estimate](Three/BeneluxSeventhFull.lean) gives

$$
2^{15}X^{26}<s^{15},\qquad X^{71}<Y^{15}<X^{79}.
$$

The [argument at degree fifteen](#the-center-exponent-ratio) sharpens the earlier bounds. The [thirteenth-power estimate](Three/BeneluxTurnWindow.lean) gives

$$
1024X^{22}<s^{13},\qquad X^{61}<8Y^{13},\qquad Y^{13}<8X^{69}.
$$

The proof bounds the sum of two complementary quotients, using the [endpoint analysis](#the-mixed-exponent-bound) below. We first describe the [earlier estimate](Three/BeneluxCenterWindow.lean) and the remainders used to improve it. The earlier bounds are

$$
X^4<4s^3,\qquad X^{13}<33Y^3,\qquad Y^3<33X^{17}.
$$

To see the symmetry, put $V=Y/X$ and $B=X^9/Y$. Their product is $X^8$. Both have the form $1+s(X^2-1)/2$, possibly with different multipliers, each at least 74. The [one-sided estimate](Three/BeneluxNineBound.lean) gives $X^4<4s^3$ and hence $X^{10}<33V^3$, using $100sX^2\le201V$. Applying the same argument to $B$ gives the upper bound on $Y$.

Here is the calculation for the one-sided estimate. Set $D=X^2$. Since $2D+2-s=2(D+1)V-sD^2$ and $V\mid D^4$, the number $A=(2D+2-s)^2/V$ is an integer. Set $b=(A+8)s-8D-24$. Then

$$
b(D-1)=2(s-4)^2-2A,\qquad A(bs+16)=(4s-b-16)^2.
$$

The first identity and $s\ge74$ rule out $b<0$. The case $b=0$ gives the [same coprime factors](Three/BeneluxEightZero.lean) as in the eighth-power argument, with $u=s-2$. Now put $c=bA-16s+8(b+16)$. The second identity gives

$$
(bs+16)(bc+256)=(b+8)^4.
$$

* If $c<0$, then $b(-c)<256$. Each pair determines $s,A,D$ in succession. A [finite check](Three/BeneluxNineTable.lean) excludes every pair using integrality, $s\ge74$ and the square condition on $D$.
* If $c=0$, then $w=(b+16)/8$ is an integer and $D=P(wP+w-1)$ with $P=w^2-w+1$. The [two factors](Three/BeneluxNineZero.lean) are coprime and $P$ cannot be a square.
* Thus $c>0$. Since $s\ge74$ the product identity gives $b\ge4$. For these $b$ we have $(b^3+16)(b+256)>(b+8)^4$, so [the same identity forces](Three/BeneluxNineSecond.lean) $s<b^2$. When $D>s$ the first identity gives $bD<2s^2$, hence $D^2<4s^3$. For $D\le s$ this last inequality is immediate.

**Exact exponents for even multipliers.** If also $s$ is even, then [two distinct primes](Three/BeneluxCenterExtremes.lean) $p,q\mid X$ satisfy

$$
v_p(Y)=9v_p(X),\qquad v_q(Y)=v_q(X).
$$

In particular this applies for odd $x$, since then $X$ is even and $2V=2+s(X^2-1)$ forces $s$ even. Neither $V$ nor $B$ is divisible by $X$ by the earlier tests. The [missing-prime argument](Three/BeneluxCenterMissing.lean) shows that each must omit a prime factor of $X$.

Indeed, writing $V=1+h(D-1)$ gives $D+1-h=(D+1)V-hD^2$, so $(D+1-h)^2=zV$ for a positive integer $z$. This puts $(D,1-h)$ on the conic $(u+v)^2=z(u+v-uv)$. If every prime of $X$ occurs in $V$, [Vieta descent with a square coordinate](Three/BeneluxVietaSquare.lean) gives $D\mid V$. The remaining exceptional coordinate $z(z+1)(z+2)$ cannot be a square because $z(z+2)$ is coprime to $z+1$ and lies between consecutive squares. The same argument applies to $B$. A prime missing from $B$ gives the factor nine, and one missing from $V$ gives the unchanged exponent.

### Endpoint exponents when the center divides a ninth power

For $Y\mid X^9$, the [two endpoint tests](Three/BeneluxTurnMixed.lean) give the following strict lower bounds on the largest prime exponent ratio at each position.

| Multiplier | Left endpoint | Right endpoint | At least one endpoint |
| --- | ---: | ---: | ---: |
| [Odd](Three/BeneluxTurnEndpoints.lean) | $>12$ | $>12$ | $>22$ |
| [Even](Three/BeneluxRegularUniform.lean) | $>59$ | $>59$ | $>118$ |

For even $s$, the [original argument](Three/BeneluxCenterEndpoints.lean) already gives

$$
y\nmid x^8,\qquad y+2\nmid(x+2)^8,\qquad
y\nmid x^{16}\ \text{or}\ y+2\nmid(x+2)^{16}.
$$

Thus each endpoint has an exponent ratio above 8 and at least one has a ratio above 16. This applies in particular when $x$ is odd. Here is how the two cases of the proof fit together.

Set $T=X^2-1$, $V=Y/X$, $B=X^9/Y$, $U=y/x$, $W=(y+2)/(x+2)$ and $g=\gcd(UW,T)$. It suffices to find a multiple $L\ge4$ of $g$ with $L^{15}<V^2$. Indeed $V\le U$, $V\le2W$, $V^2\le UW$ and $2L^7<V$. If $y\mid x^8$, then $U\mid x^7$ and hence $U\mid\gcd(U,x)^7$, contradicting $V\le U$. The right endpoint works the same way. If both sixteenth powers suffice, then $UW\mid T^{15}$, so $V^2\le UW\le g^{15}$. See [the common argument](Three/BeneluxRegularJumps.lean).

Apply [the conic descent](Three/BeneluxCenterClassify.lean) to the smaller of $V,B$. The [resulting classification](Three/BeneluxCenterCases.lean) has two branches.

* **Coprime factors.** Here $X=RS$, $V=R^8$, $B=S^8$ with $R,S>1$ coprime. Then $R^4-S^4=tT$ and [the endpoint gcd divides](Three/BeneluxRegular.lean) $L=|4t^2-25|$. Two steps of [descent](Three/BeneluxRegularMove.lean) on the squares $R^2,S^2$ followed by [two quartic obstructions](Three/BeneluxRegularQuartic.lean) give $|t|^{11}<X^2$. The [size comparison](Three/BeneluxRegularSize.lean) gives $L^{15}<R^{16}$.
* **The orbit through zero.** Write $U_0=0$, $U_1=1$, $U_{j+2}=(z+2)U_{j+1}-U_j$ for an integer $z>0$. For some $n\ge2$, $X^2=zU_{n+1}F$ with $F=U_{n+1}-U_n$. The identity $F^2=1+zU_n U_{n+1}$ makes $F$ coprime to $zU_{n+1}$. Thus [both factors are squares](Three/BeneluxCenterTrace.lean). A [Jacobi symbol test](Three/BeneluxOrbitSign.lean) excludes odd $z$. Both complementary factors are even, so the congruence of $x,y$ modulo 8 forces $8\mid X$. A [second parity argument](Three/BeneluxOrbitEven.lean) gives $16\mid z$, which also forces $s\equiv2\pmod{32}$. For $n=2$, $F=z^2+3z+1$ lies strictly between squares. Thus $n\ge3$, and the smaller factor $zF^4$ is at least $z^{13}$. Now $V+B=2X^4+zT^2$, so [the endpoint gcd divides](Three/BeneluxCenterTraceDivisor.lean) $L=4z-25$ and [the size bound](Three/BeneluxCenterTraceBound.lean) follows.

### Excluding three simultaneous ninth powers

The theorem [no_three_ninths](Three/BeneluxDividingNine.lean) rules out the conjunction

$$
y\mid x^9,\qquad y+1\mid(x+1)^9,\qquad y+2\mid(x+2)^9.
$$

It assumes only $x<y$, equal prime supports at the three positions and $x+i\mid y+i$ for $i=0,1,2$. Equivalently, at some position a prime exponent increases by a factor strictly greater than nine. The position need not be specified in advance.

Here is the argument for odd $s$. The preceding section handles even $s$. Put $X=x+1$, $Y=y+1$, $T=X^2-1$, $V=Y/X$, $B=X^9/Y$ and $M=(y/x)((y+2)/(x+2))$. Then $VB=X^8$ and $MT+1=V^2(T+1)$. The two endpoint divisibilities give $M\mid T^8$.

**The endpoint bound.** Put $g=\gcd(M,T)$. Since $M\mid g^8$ and $V^2\le M$, we have $V\le g^4$. Use the same integer parameter as in the center estimate,

$$
A V=(2X^2+2-s)^2.
$$

The identities $2V=2+sT$ and $4M=4(s+1)+s(s+4)T+s^2T^2$ give $g\mid4(s+1)$. Also

$$
2(A-25)=2(s+1)(s-9)+T(32-8s-As+8T).
$$

Since $s-9$ is even, $g\mid2(A-25)$. The [resulting bound](Three/BeneluxFourthDivisor.lean) is $V\le (2(A-25))^4$ provided $A\ne25$.

**Why 25 is impossible.** The endpoint quotients are coprime. Choose an odd quotient. The [sixth-power obstruction](Three/BeneluxEndpointSix.lean) supplies an odd prime $p\mid T$ with $v_p(M)\ge v_p(T)+3$. If $A=25$, eliminating $s+1$ gives $4M(s-9)=TQ$ where

$$
Q=s^3-5s^2+30s-64+T((s-9)s^2-16).
$$

Then $p^3$ divides both $Q$ and $4M$. As $s\equiv-1\pmod p$, we get $Q\equiv-100\pmod p$, so $p=5$. The [congruence modulo 125](Three/BeneluxTwentyFiveLocal.lean) now forces $125\mid100$. This [exclusion of 25](Three/BeneluxTwentyFive.lean) uses neither the center ninth power nor the parity of $s$.

**A fourth remainder.** The [symmetry identity](Three/BeneluxFourthPair.lean) gives

$$
4(V+B)=8X^4+A T^2,\qquad 4X^4\le(A+8)V.
$$

In particular $A\ge200$, since $0\le A<200$ would imply $V\le350^4$, contradicting $X\ge1000$. The parameter $A$ is the same for $V$ and $B$. For this step take the smaller of the two and write $s$ for its multiplier. Both multipliers are odd, as is $A$. Then $74\le s\le2X^2+2$ and $As\le8X^2$.

With $b,c$ from the [two-sided estimate](#a-two-sided-bound-in-the-ninth-power-case), put $d=(A+8)c-16b-512$. The [next identity](Three/BeneluxFourthDescent.lean) is

$$
(bc+256)(cd+4096)=(c-32)^4.
$$

All three remainders are odd. If $d<0$ then $0<c(-d)<4096$. A [kernel computation](Three/BeneluxFourthNegative.lean) checks all 34,707 positive pairs. Each determines $b,A,s,X^2$ in turn, and none passes the integrality and square tests. Thus $d>0$, giving $c>64$ and $c^3>4096b$.

The earlier identities give $7b<s$ and $c<b$. Now $A(bs+16)=(4s-b-16)^2$ and $A(bc+256)=(c-4b-64)^2$ give $Ab<16s$ and $Ac<16b$. Thus $A^3<b^2$ and $A^2b<128X^2$. Combining the estimates gives

$$
A^7<16384 X^4\le65536(A+8)(A-25)^4.
$$

This is [impossible](Three/BeneluxFourthClash.lean) since the polynomial $A^7-65536(A+8)(A-25)^4$ has strictly positive coefficients when expanded in $A-200$. The proof uses no separate numerical lower bound on $y$.

### The mixed exponent bound

Here $Y\mid X^9$ is the only reverse divisibility we assume. Keep $V=Y/X$, $B=X^9/Y$, $T=X^2-1$, $U=y/x$, $W=(y+2)/(x+2)$ and $g=\gcd(UW,T)$. Define

$$
G=\gcd(U,x)\gcd(W,x+2).
$$

**Odd multipliers.** Again let $AV=(2X^2+2-s)^2$. The [parity calculation](Three/BeneluxDivisorParity.lean) gives $16\mid T$. The [sharper divisibilities](Three/BeneluxDivisorTriple.lean) are $g\mid A-25$ and $2G\mid A-25$, with $A\equiv1\pmod8$. The prime support of $UW$ lies in that of $g$. Using this and the exclusion of $25$, the [small parameter analysis](Three/BeneluxDivisorBound.lean) gives $A\ge129$.

Use the smaller of $V,B$ as before. The [fourth remainder](Three/BeneluxFourthDescent.lean) still gives $64<c<b$, $A^2b<128X^2$ and $Ac<16b$. Its product identity forces $d<c$. The equation $A(cd+4096)=(d-4c+256)^2$ then gives $Ad<16c$. To get a lower bound for $d$, take two more steps,

$$
e=(A+8)d-16c+2048,\qquad f=(A+8)e-16d-8192.
$$

The [new identities](Three/BeneluxLastSize.lean) include

$$
(cd+4096)(de+65536)=(d+128)^4,\qquad
(de+65536)(ef+1048576)=(e-512)^4.
$$

Suppose $d<210A$. The remainders $d,e,f$ are odd and agree modulo 8. If $e<0$, then $d(-e)<65536$. There are 51,754 pairs of positive integers $(d,-e)$ satisfying these restrictions. Lean [checks the pairs](Three/BeneluxLastTable.lean) by testing the product identity for divisibility, then reconstructing $A$ and $8X^2$ backwards. The [sign proof](Three/BeneluxLastNegative.lean) gives $e>0$. The first identity and $A(de+65536)=(e-4d-1024)^2$ imply $e<d$ and $e<3520$. If $f<0$, then $e(-f)<1048576$, leaving 618,464 pairs for the second check. Thus $f>0$. The second identity now gives $1024<e$ and $f<e$, so

$$
129\cdot1048576\le A(ef+1048576)=(f-4e+4096)^2\le9984^2,
$$

a contradiction. Consequently $210A\le d$, giving $210A^5<32768X^2$.

Together with $4X^4\le(A+8)V$, the [polynomial comparison](Three/BeneluxLastClash.lean) gives $(A-25)^{15}<V^2$ and $(A-25)^{17}<2^{17}V^2$. In particular $G^{17}<V^2\le UW$. If both eighteenth powers suffice, then $U\mid x^{17}$ and $W\mid(x+2)^{17}$, giving $UW\mid G^{17}$, impossible. Also $G^8<\min(U,W)$, so [each ninth power fails](Three/BeneluxLastEndpoints.lean).

**One more sign test.** We now remove the restriction $d<210A$ from the test for $f>0$ and prove positivity of the next remainder

$$
g_7=(A+8)f-16e+32768.
$$

The key to the [divisor search](Three/BeneluxTurnDivisors.lean) is that a sign change from $u>0$ to $-k<0$ gives

$$
q=4t^2-uk>0,\qquad Aq=(-k-4u+8t)^2,\qquad q\mid(u-t)^4.
$$

Here $t=512$ for $u=e$ and $t=-2048$ for $u=f$. We also have $q\mid(4t-k)^4$ by squaring $(4t-k)^2=k(k+4u-8t)+4q$. Thus either coordinate determines a short divisor search. For a divisor of $b^4$, enumerate products $d_1d_2d_3d_4$ with $d_4\mid d_3\mid d_2\mid d_1\mid |b|$. Recover the remaining coordinate from $uk=4t^2-q$ and run the recurrence backwards.

* If $e\ge3520$ and $f=-k<0$, then $k<298$. The [extra check](Three/BeneluxTurnSix.lean) finishes the [sixth step](Three/BeneluxTurnPositive.lean).
* If $g_7=-k<0$, then $fk<4096^2$. Checking [odd $f<4096$](Three/BeneluxTurnFirst.lean) and [odd $k<4096$](Three/BeneluxTurnOther.lean) covers [all sign changes](Three/BeneluxTurnSeventh.lean).

The [height estimate](Three/BeneluxTurnHeight.lean) now gives

$$
7500<f,\qquad 1024^2A<(f+4096)^2,\qquad A^6(f-8)<2^{23}X^2.
$$

In particular $A^6<1120X^2$ and $A^{13}<2^{28}X^4$. For the [endpoint comparison](Three/BeneluxTurnEndpoints.lean) put $a=\gcd(U,x)$ and $b=\gcd(W,x+2)$. Both are greater than one by the support equalities. They are coprime, so they differ. Consequently $2ab\mid A-25$ gives $2j(j+1)+25\le A$ with $j=\max(6,\min(a,b))$, where the case $j=6$ uses $A\ge129$.

Combining the height estimate with $4X^4\le(A+8)V$ gives $2\max(a,b)^{11}<V$. The [polynomial comparison](Three/BeneluxTurnPolynomial.lean) gives $5j^{21}<4V$. Since $V\le U$ and $4V\le5W$, each endpoint fails the twelfth-power test, and at least one fails the twenty-second-power test. Indeed, $y\mid x^{k+1}$ would imply $U\le a^k$, with the corresponding implication for $W$.

**Even multipliers.** Here the [uniform bounds](Three/BeneluxRegularUniform.lean) give $X>2^{297}$ and endpoint ratios above $59$ at each endpoint and above $118$ at one. For even $X$ see the [two cases](#even-centers-dividing-a-ninth-power) below. For odd $X$, write $X=RS$ with $R>S$ coprime, $\{V,B\}=\{R^8,S^8\}$ and $t=(R^4-S^4)/T$. If $s\equiv2\pmod4$, the [stronger result](#odd-centers-with-twice-an-odd-multiplier) applies. For $4\mid s$, the parameter $t$ is even. The [square tests](Three/BeneluxRegularParameter.lean) force the recurrence index $k\ge17$ and $t^{2k-1}\ge2^{297}$. They cover both initial pairs $(1,1)$ and $(t-1,1)$. For the latter, $t\equiv2\pmod8$, $4\mid k$, $k\ge20$ and every divisor of $2k+1$ is congruent to $\pm1$ modulo eight. The [growth estimates](Three/BeneluxRegularDoubleHeight.lean) then give the [endpoint bounds](Three/BeneluxRegularDoubleJumps.lean).

**Size of the center.** The [fifth-power estimate](Three/BeneluxFifthWindow.lean) gives $4(V+B)^5<X^{22}$. For odd $s$, use $5(f+4096)\le8(f-8)$ in the new height estimate to obtain $(A+8)^{13}<2^{29}X^4$. Since $4(V+B)=8X^4+AT^2$, this gives $(V+B)^{13}<8X^{56}$. Using $VB=X^8$, $Y=XV$ and $2V\le sX^2$ yields the [thirteenth-power bounds](Three/BeneluxTurnWindow.lean).

For even $s$, the [last ratio in the recurrence](Three/BeneluxRegularRatio.lean) gives $R^{33}<S^{34}$ in the coprime case. The orbit through zero also gives $V^{33}<B^{34}$ and $B^{33}<V^{34}$ using $Z^{105}\le\min(V,B)$ and $V+B=2X^4+ZT^2$. Thus in both cases the [even-multiplier bounds](Three/BeneluxRegularWindow.lean) are

$$
2^{67}X^{130}<s^{67},\qquad X^{331}<Y^{67}<X^{339}.
$$

### The center exponent ratio

For every all-dividing triple the [center exponent theorem](Three/BeneluxSeventhBothCenter.lean) gives

$$
Y^7\nmid X^{61}.
$$

Thus some prime $p\mid X$ has $7v_p(Y)>61v_p(X)$. If $Y\mid X^9$, there is also a distinct prime $q\mid X$ with $7v_q(Y)<9v_q(X)$. The two ratios differ by more than $52/7$. Under the same hypothesis the [size bound](Three/BeneluxSeventhFull.lean) gives

$$
2^{15}X^{26}<s^{15},\qquad X^{71}<Y^{15}<X^{79}.
$$

When $X$ is fourth-power-free, each denominator is at most three and the [two ratios](Three/BeneluxThirdCenter.lean) must be exactly $9$ and $1$. Under the ninth-power hypothesis with even $s$, the [same exact result](Three/BeneluxCenterExtremes.lean) holds for arbitrary $X$.

**The odd multiplier.** Take $V=Y/X$, $B=X^9/Y$, $T=X^2-1$ and $L=2X^2+2-s$. The argument starts from

$$
VB=X^8,\qquad L^2=AV,\qquad 4(V+B)=8X^4+AT^2,\qquad A\ge129,\quad A\equiv1\pmod8.
$$

The [two finite tests](Three/BeneluxSeventhCoverage.lean) control the sign of the eighth remainder. Retaining $A+7$ through [six earlier steps](Three/BeneluxSeventhSteps.lean) gives $(A+7)^6 f<2^{23}X^2$ and then [the sharper estimate](Three/BeneluxSeventhTight.lean) $(A+8)^{15}<2^{30}X^4$. The [sum comparison](Three/BeneluxSeventhWindow.lean) gives $(V+B)^{15}<X^{64}$. Applying this to each summand and using $VB=X^8$ gives the two bounds on $Y$.

The [separation argument](Three/BeneluxSeventhBoth.lean) excludes $V\mid B^{27}$ and $B\mid V^{27}$. If $V\mid B^{27}$, then $\gcd(V,B)\mid A$ would give $V\mid A^{27}$ and hence $L\mid A^{14}$. Set $k=A^{14}/L$. Then $k^2V=A^{27}$. Since $4X^4\le(A+8)V$, the bound on $A+8$ gives $k^2<2^{28}A^{13}$. Completing the square gives an integer $z$ with

$$
z^2=A^{14}+16A^{13}-8k.
$$

Write $|z|=P(A)+2u$ where
$P(A)=A^7+8A^6-32A^5+256A^4-2560A^3+28672A^2-344064A$.
The [gcd calculation](Three/BeneluxSeventhBothReduction.lean) gives $h=\gcd(A^2,z)$ with $h\mid u^2$, $h\mid172032A-u$ and $|k|\le h^7$.

* If $8h\le A$, the [small error estimate](Three/BeneluxSeventhBothEstimate.lean) and parity rule out the square.
* Otherwise, for $A<65537$ the [short progression test](Three/BeneluxSeventhBothBelow.lean) checks the possible $u$ for each divisor $h$ of $A^2$. For $A\ge65537$, enumerate the eligible divisors of $u^2$ instead. Writing $172032A=u+jh$ fixes $j$ modulo $65536$ because $A\equiv1\pmod8$ and $h$ is odd. The [large-parameter test](Three/BeneluxSeventhBothWide.lean) needs at most 21 candidates for each such divisor.

The same proof with $V,B$ interchanged gives the other exclusion. Thus some prime has $v_p(V)>27v_p(B)$, and another has $v_q(B)>27v_q(V)$. Substituting $V=Y/X$ and $B=X^9/Y$ gives the two claimed ratios.

**The earlier ratio $26/3$.** The [previous center theorem](Three/BeneluxThirdCenter.lean) proves $Y^3\nmid X^{26}$ and gives the complementary ratio below $4/3$ under the ninth-power hypothesis.

It suffices to consider $Y\mid X^9$ and odd $s$. Take $V=Y/X$, $B=X^9/Y$ and $T=X^2-1$. The [separation theorem](Three/BeneluxThirdSeparation.lean) gives

$$
V\nmid B^{23},\qquad B\nmid V^{23}.
$$

The first gives $v_p(Y)-v_p(X)>23(9v_p(X)-v_p(Y))$ for some $p$, yielding the desired lower bound. The second gives the upper bound at $q$.

Write $L=2X^2+2-s$. The odd case of the mixed exponent argument gave

$$
VB=X^8,\qquad L^2=AV,\qquad 4(V+B)=8X^4+AT^2,
$$

with $A\ge129$, $A\equiv1\pmod8$, $A^6<1120X^2$ and $A^{13}<2^{28}X^4$. Since $g=\gcd(V,B)$ divides $X^4$ and is coprime to $T$, the sum identity gives $g\mid A$. If $V\mid B^{23}$, then $V\mid g^{23}\mid A^{23}$ and $L\mid A^{12}$. Put $k=A^{12}/L$. Then $k^2V=A^{23}$ and the [quotient estimates](Three/BeneluxTurnLimits.lean) give $|k|\le580A^6$, or $|k|\le72A^6$ for $A\ge16385$. Completing the square in $2V=2X^4-LT$ gives

$$
(4kX^2-A^{12})^2=A^{12}(A^{12}+16A^{11}-8k).
$$

Hence there is an integer $z$ with $z^2=A^{12}+16A^{11}-8k$. Write

$$
P=A^6+8A^5-32A^4+256A^3-2560A^2+28672A,\qquad |z|=P-2u.
$$

The [offset estimates](Three/BeneluxSixthOffset.lean) give $154000\le u\le173400$, narrowing to $171730\le u\le172190$ when $A\ge16385$. Since $k\mid A^{12}$, the integer $k$ is odd. Reducing the equation modulo 16 shows $u\equiv2,3\pmod4$. In particular $u\ne172032$.

Set $h=\gcd(A^2,z)$. The [gcd argument](Three/BeneluxSixthReduction.lean) gives

$$
k\mid h^6,\qquad h\mid14336A-u,\qquad h\mid u^2.
$$

Indeed $k\mid z^4$ by squaring the equation, so $k$ divides both $A^{12}$ and $z^6$. The relation $h\mid P-2u$ and the oddness of $h$ give the second divisibility. Squaring gives the third since $h\mid A^2$. The [final test](Three/BeneluxSixthError.lean) uses this information to rule out the necessary condition

$$
A^{12}+16A^{11}-(P-2u)^2\mid8A^{12}.
$$

* **Below $16385$.** When $2h<A$, we have $8|k|<A^6$. The only candidates for $|z|$ are the [two integers bracketing](Three/BeneluxSixthBracket.lean) $\sqrt{A^{12}+16A^{11}}$. Otherwise the [finite check](Three/BeneluxSixthBelow.lean) runs through divisors $h\mid A^2$ with $A\le2h$. Each such $h$ fixes $u\equiv14336A\pmod h$. The [sixteen blocks](Three/BeneluxSixthShortTest.lean) cover every $A\equiv1\pmod8$ in this range.
* **At least $16385$ with $A<8h$.** For each of the 461 offsets, enumerate $h\mid u^2$. Write $14336A=u+jh$. We have $0\le j<114688$. Since $A\equiv1\pmod8$ and $h$ is odd, the residue of $j$ modulo $16384$ is fixed. That leaves [at most seven tests](Three/BeneluxSixthWide.lean) for each $h$.
* **At least $16385$ with $8h\le A$.** Now $262144|k|\le A^6$. Set $d=172032-u$. Expanding the square and [bounding the remainder](Three/BeneluxSixthNarrow.lean) gives $1\le d\le131$ and $2162670\le(A+13)d\le2162706$. The kernel checks the 37 possible products against the 131 possible values of $d$.

Interchanging $V,B$ gives the second separation.

**The earlier ratio $95/11$.** The [twenty-first-power proof](Three/BeneluxSixthSeparation.lean) has a simpler divisor test. If $V\mid B^{21}$, then $V\mid g^{21}\mid A^{21}$. Hence $L\mid A^{11}$. Write $k=A^{11}/L$, so $k^2V=A^{21}$. The [quotient estimates](Three/BeneluxTurnLimits.lean) give $|k|\le580A^5$, improving to $72A^5$ for $A\ge16385$.

Since $2V=2X^4-LT$, completing the square gives

$$
(4kX^2-A^{11})^2=A^{10}(A^{12}+16A^{11}-8kA).
$$

Therefore $z^2=A^{12}+16A^{11}-8kA$ for some integer $z$. Write

$$
P=A^6+8A^5-32A^4+256A^3-2560A^2+28672A,\qquad |z|=P-2u.
$$

The parity of $z$ makes $u$ integral. Since $A$ is odd and divides $P$ and $z^2$, it divides $u^2$. The [polynomial bounds](Three/BeneluxSixthBarrier.lean) give $154000\le u\le173400$ in general and $171730\le u\le172190$ for $A\ge16385$. A necessary condition from $k\mid A^{11}$ is

$$
A^{12}+16A^{11}-(P-2u)^2\mid 8A^{12}.
$$

The [divisor test](Three/BeneluxSixthDivisors.lean) excludes all such pairs. Below $16385$ there are [2,032 possible values](Three/BeneluxSixthSmall.lean) of $A\equiv1\pmod8$ starting at $129$. For each, enumerate $h=\gcd(A,u)$ using $h\mid A\mid h^2$, and test multiples of $h$ in the interval for $u$. Above the cutoff there are [461 possible offsets](Three/BeneluxSixthLarge.lean). For each one enumerate the divisors of $u^2$. Interchanging $V$ and $B$ proves the other nondivisibility.

**The earlier ratio $43/5$.** The [nineteenth-power argument](Three/BeneluxQuarticCenter.lean) used only $210A^5<32768X^2$. Assuming $V\mid B^{19}$ gives $L\mid A^{10}$, so here put $k=A^{10}/L$. Then $k^2V=A^{19}$ and $|k|\le81A^5$.

Now $2V=2X^4-LT$. Completing the square gives

$$
(4kX^2-A^{10})^2=A^{10}(A^{10}+16A^9-8k).
$$

Thus the expression in parentheses on the right is an integer square $z^2$. Put $P(A)=A^5+8A^4-32A^3+256A^2-2560A$. A [polynomial comparison](Three/BeneluxFifthBarrier.lean) gives $|z|=P(A)+2u$ with $12950\le u\le14500$. Since $k$ is odd, reducing the square modulo $16$ gives $u\equiv1$ or $2\pmod4$.

For the earlier [seventeenth-power bound](Three/BeneluxFifthDivisors.lean) we had $A\mid u^2$. The [new argument](Three/BeneluxWideBarrier.lean) uses $h=\gcd(A^2,z)$ instead. As $k\mid A^{10}$, squaring $z^2=A^9(A+16)-8k$ gives $k\mid z^4$. Hence $k\mid h^5$. Reducing $P(A)+2u$ modulo $h$ gives $h\mid1280A-u$ and therefore $h\mid u^2$.

* If $A<8h$, write $1280A=u+jh$. Then $0\le j<10240$. The congruence $A\equiv1\pmod8$ fixes $j$ modulo $2048$ because $h$ is odd. Lean [checks five candidates](Three/BeneluxWideDivisors.lean) for each eligible divisor of $u^2$.
* If $A\ge8h$, then $32768|k|\le A^5$. Put $d=14336-u$. Expanding $2k$ gives leading terms $dA^5+(8d-172032)A^4$. The [remainder estimate](Three/BeneluxNarrowBound.lean) gives $d>0$, $Ad\le172044$ and $(A+15)d\ge172020$, leaving [at most 41 integers](Three/BeneluxNarrowDivisors.lean) for each $d$.

In both cases the check rules out $A^{10}+16A^9-(P(A)+2u)^2\mid8A^{10}$, which would follow from $k\mid A^{10}$. Interchanging $V$ and $B$ gives the other nondivisibility.

### Even centers dividing a ninth power

Suppose $2\mid X$ and $Y\mid X^9$. Then [the two cases](Three/BeneluxEvenNinth.lean) force either $60\mid X$ or $8\mid X$. The last two columns below give strict lower bounds on the largest prime exponent ratio at the indicated endpoints.

| Condition | Size | Each endpoint | At least one endpoint |
| --- | ---: | ---: | ---: |
| Every even $X$ | $X>2^{297}$ | $>59$ | $>118$ |
| Even $X$ with $60\nmid X$ | $8\mid X$ and $X>2^{799}$ | $>227$ | $>454$ |

**Coprime case.** Up to interchanging $V,B$, write $V=R^8$, $B=S^8$, $X=RS$ with $R>S$ coprime and $R^4-S^4=tT$. The [divisibility argument](Three/BeneluxRegularCenter.lean) forces $60\mid X$ by proving the factors [four](Three/BeneluxRegularParity.lean), [three](Three/BeneluxRegularThree.lean) and [five](Three/BeneluxRegularFive.lean) separately. Iterating $(a,b)\mapsto(a+t(b+ta),b+ta)$ from $(1,1)$ reaches $(R^2,S^2)$ at an [index](Three/BeneluxRegularLength.lean) $k\ge11$ congruent to $1,11,19$ or $29$ modulo $30$. The case $t=1$ would force both coprime endpoint quotients to be powers of seven. Otherwise $t\ge15$. A [square comparison](Three/BeneluxRegularEleven.lean) excludes $k=11$, so $k\ge19$. For $k=19,29,31$, direct square tests exclude odd $t<264$. Consequently $t\ge264$ or $k\ge39$. The [growth estimates](Three/BeneluxRegularLastHeight.lean) give $X>2^{297}$ and $|4t^2-25|^{117}<V^2$, yielding the [first row](Three/BeneluxTurnMixed.lean).

**Orbit through zero.** Here $8\mid X$ and $V+B=2X^4+ZT^2$ for a positive multiple $Z$ of $16$. Take $U_0=0$, $U_1=1$ and $U_{j+2}=(Z+2)U_{j+1}-U_j$. The factors $ZU_{n+1}$ and $U_{n+1}-U_n$ of $X^2$ are squares. [Jacobi symbols](Three/BeneluxTraceJacobi.lean) give [three more squares](Three/BeneluxTraceClass.lean) $Z(n+1),V(n+1),B(n+1)$, and [doubling](Three/BeneluxTraceDyadic.lean) excludes $8\mid n+1$. [Polynomial comparisons](Three/BeneluxTraceIndex.lean) force $n\ge26$.

Write $m=n+1$ and $N=2n+1$. The argument uses both indices.

* For each odd divisor $d\mid m$, [descent to the smaller index](Three/BeneluxTraceStride.lean) gives that $dU_d$ is square. In particular every prime $p\mid m$ [divides $Z$ or $Z+4$](Three/BeneluxTraceRamified.lean), with $p\equiv1\pmod8$ required in the second case for odd $p$. The [small-prime tests](Three/BeneluxTraceFactors.lean) show that if an odd prime $p\le41$ divides $m$, then $m$ is odd, $p\mid Z$ and $p\equiv3\pmod4$.
* None of $9,21,33,49$ divides either $m$ or $N$. The [prime tests](Three/BeneluxTraceOther.lean) exclude $5,13,29,37$ as factors of $N$. The [composite tests](Three/BeneluxTraceMixed.lean) use the square condition on $U_{n+1}-U_n$ at smaller indices.

The [uniform square obstruction](Three/BeneluxTraceUniform.lean) applies to the recurrence sampled at multiples of an index $r$. It compares a weighted binomial sum with an [integer formed from traces](Three/BeneluxTraceRound.lean). For a prime $p\equiv1\pmod4$ dividing $m$, take $r=m/p$. The [cofactor bound](Three/BeneluxTraceSupport.lean) forces $r<\lfloor p/4\rfloor+3$, which eliminates the alternative for odd primes dividing $Z+4$. The [combined theorem](Three/BeneluxEvenNinth.lean) retains the following conditions on the same $Z,n$.

* The [prime count](Three/BeneluxTraceCenter.lean) gives at least six distinct primes in $X$, at least seven for even $m$, and at least eight for $4\mid m$. Thus, if $X$ is even and $60\nmid X$, [at least ten primes](Three/BeneluxTraceTen.lean) divide the product of the three entries.
* The [upper bound on the parameter](Three/BeneluxTraceEnvelope.lean) is $Z<5(\lfloor k/4\rfloor+1)4^{\lfloor k/4\rfloor}$, with $k=m/2$ for even $m$, $k=m$ for $m\equiv1\pmod4$ and $k=2m-1$ otherwise.
* Every prime dividing $m$ divides $Z$. The index $m$ has [at most three prime factors](Three/BeneluxTraceLength.lean) counted with multiplicity, and $m\mid Z$ unless $m$ is a prime cube.
* An [even index](Three/BeneluxTraceEvenShape.lean) is $2p$ or $4p$ with $p>41$ prime. For an [odd composite index](Three/BeneluxTraceOddShape.lean) the smallest prime is $3$ modulo four. If $m=pqr$ with primes $p\le q\le r$, then $q$ is also $3$ modulo four and $r<2\lfloor pq/4\rfloor+3$. The [least prime bound](Three/BeneluxTraceTriple.lean) gives $Z^2<2^{p+1}$ and $p\ge23$, with $p\ge47$ unless $m=p^3$.
* The index $N=2m-1$ is [fourth-power-free](Three/BeneluxTracePower.lean). If $p^2\mid N$ for a prime $p$, then $N<p^4$. For at least four prime factors counted with multiplicity, the smallest is $3$ modulo four, occurs once, and [all intermediate primes](Three/BeneluxTraceMiddle.lean) are $1$ modulo eight. With at least five factors, the [two smallest](Three/BeneluxTraceSecond.lean) satisfy $p\mid q-1$ or $p\mid q+1$, and $6p\le q+1$.

For $27\le m\le200$ the [finite classification](Three/BeneluxOrbitHeight.lean) leaves only square-free values apart from $121,172,188$. In particular the only candidates below $67$ are $31,47,57,61$. For each of these, $64\mid Z$ and $Zm$ square imply $Z=64mw^2$. At $31,47$ we test $U_m-U_{m-1}$. At $57,61$ the [coprime factorization](Three/BeneluxTraceSplit.lean) gives a square $U_{(m+1)/2}-U_{(m-1)/2}$. The [polynomial comparisons](Three/BeneluxOrbitExtra.lean) exclude $w\ge2$ in three cases and $w\ge288$ at $m=47$. The kernel checks the remaining positive values directly.

We are left with $n\ge66$ and $Z\ge4288$, or $n\ge85$ and $Z\ge688$, or $n\ge200$ and $Z\ge16$. In all three cases the [growth bounds](Three/BeneluxOrbitJump.lean) are

$$
2^{3196}<Z^{1+4n}\le\min(V,B),\qquad
(4Z-25)^{453}<\min(V,B)^2.
$$

Since $VB=X^8$, this forces $X>2^{799}$. The second inequality gives the endpoint thresholds $227$ and $454$.

### Odd centers with twice an odd multiplier

Suppose $Y\mid X^9$, $X$ is odd and $s\equiv2\pmod4$ in $2(y-x)=s x(x+1)(x+2)$. Then [the center and endpoint bounds](Three/BeneluxEvenNinth.lean) give

$$
X>2^{938},\qquad X\equiv\pm1,\pm11\pmod{40}.
$$

Each endpoint has a prime exponent ratio above $215$, and at least one has a ratio above $430$. The orbit through zero is impossible because $X$ is odd. In the coprime case take $R>S$ and $t=(R^4-S^4)/T$ as above. The [second initial pair](Three/BeneluxRegularSecond.lean) is $(t-1,1)$, and $t\mid X^2+1$. A [calculation modulo five](Three/BeneluxRegularCycle.lean) gives $k\equiv1$ or $13\pmod{60}$. A [square comparison](Three/BeneluxRegularThirteen.lean) rules out $k=13$. With the [test modulo 29](Three/BeneluxRegularTwentyNine.lean), the two remaining ranges are $t\ge241,\ k\ge61$ and $t\ge89,\ k\ge73$. The [growth argument](Three/BeneluxRegularOddHeight.lean) gives the size bound and $|4t^2-25|^{429}<V^2$. The [signs at the individual endpoints](Three/BeneluxRegularForty.lean) give the four residues modulo $40$.

### Additional center bounds at large heights

The [valuation bounds](Three/BeneluxMassJumps.lean) strengthen $Y^7\nmid X^{61}$ at two explicit heights, for every all-dividing triple. If $X\ge2^{268}$ then $Y^4\nmid X^{35}$. If $X\ge2^{5429}$ then $Y^9\nmid X^{79}$. Under $Y\mid X^9$ the [two-sided forms](Three/BeneluxMassSeparation.lean) also force another ratio below $5/4$ and $11/9$, respectively.

For the ninth-power hypothesis there are quantitative restrictions even below these heights. With $V=Y/X$ and $B=X^9/Y$, the [common divisor bound](Three/BeneluxMassCenter.lean) gives $\gcd(V,B)^{15}<2^{30}X^4$. Every positive $H$ with $Y^7\mid H X^{61}$ or $X^9\mid H Y^7$ satisfies $X<2^{175}H^8$. Apply this to the least such multipliers to measure how far the two divisibilities fail. The [eighth-order remainder](Three/BeneluxMassEighth.lean) also gives a [growth estimate](Three/BeneluxMassWindow.lean)

$$
X^{14}<2^7s^8,\qquad X^{38}<2^{15}Y^8,\qquad Y^8<2^{15}X^{42}.
$$

### When the center divides a tenth power

If $Y\mid X^{10}$, the [two-sided estimates](Three/BeneluxTenthWindow.lean) are

$$
X^{16}<2^{18}s^{19},\qquad X^{73}<2^{37}Y^{19},\qquad Y^2<1025X^{15}.
$$

The [lower bound](Three/BeneluxTenthHeight.lean) uses the reduced fraction $r/d=(s-2)^4/V$. Here $d^9\mid V$ and $s+32d\le2r$ by [reduction modulo the multiplier](Three/BeneluxTenthRatio.lean). For the [upper bound](Three/BeneluxTenthReverse.lean), the new complement $B=X^{10}/Y$ satisfies $2B=2X+tT$ with $t>0$ and $X<256t^2$.

Suppose also $Y\nmid X^9$. Set $N=s/2-1$ for even $s$ and $N=s-2$ for odd $s$. The denominator of $N^4/V$ in lowest terms is [exactly](Three/BeneluxTenthNormalized.lean) $D=X/\gcd(X,B)$. In particular $D>1$ and $D^2\mid N$, excluding squarefree $N$. There is a [prime](Three/BeneluxTenthPower.lean) $p\mid X$ with

$$
v_p(Y)>9v_p(X),\qquad v_p(N)=2v_p(X),\qquad p^{4v_p(N)}<N^3.
$$

If $N=p^a u$ with $p$ prime, $p\nmid u$ and $u$ squarefree, then [necessarily](Three/BeneluxTenthFamily.lean) $a=2k$ for $k=v_p(X)>0$ and $p^a<u^3$. Moreover the [support calculation](Three/BeneluxTenthSupport.lean) gives $V\mid p^{9k}u$ and $X^2\le2p^{7k}$.

### Prime counts and simultaneous divisibility

At least [four distinct primes](Three/BeneluxSignFour.lean) divide $x(x+2)$. For even $x$, endpoint divisibility forces $x\equiv y\pmod4$. Halving the endpoints gives a matching pair of consecutive numbers starting at $x/2$ and $y/2$. A prime of the old center divides the new gap and neither entry. This forces at least two primes at each of the two coprime halves. Together with the odd case and the two primes required at the center, this gives [six distinct primes](Three/BeneluxCenterProfile.lean) in $x(x+1)(x+2)$. In particular, for even $x$ at least one endpoint has two distinct odd prime factors.

Write $U=y/x$, $V=(y+1)/(x+1)$ and $W=(y+2)/(x+2)$. To measure how much of the powers of $s+1$ and $s-2$ occurs in the quotients, put

$$
E=\gcd(\gcd(s+1,V-1)^3,UW),\quad F_i=\gcd((s-2)^i,V),\quad
L_i=\frac{(s+1)^3}{E}\frac{(s-2)^i}{F_i}.
$$

The [cubic calculation](Three/BeneluxValCubic.lean) shows that $t=((s-2)^3+(5s^2+s+23)V)/(EF_3)$ is integral, $s\mid16t+30L_3$ and $10s^3t<27X^2L_3$. The [combined estimates](Three/BeneluxValBounds.lean) give

$$
s<1154L_5\qquad\text{or}\qquad s^6<19000X^2L_5.
$$

When $(s+1)^3\mid UW$ we also have the following implications.

| Extra divisibility | Necessary bound |
| --- | --- |
| $(s-2)^3\mid V$ | $s^4<45X^2$ |
| $(s-2)^4\mid V$ | $s^5<2333X^2$ |
| $(s-2)^5\mid V$ | $s^6<19000X^2$ |

The [Jacobi symbol tests](Three/BeneluxSignCentre.lean) show that if $s\equiv16\pmod{24}$, some odd prime occurs to odd multiplicity in $s+1$ and is absent from $x(x+2)$, or occurs to odd multiplicity in $s-2$ and is absent from $X$. For odd $x$ and $s=2(1+m^2)$ with $3\nmid m$, the center must be divisible by 3.

### From 531 to 1154

The same [residue check](Three/BeneluxQuotRange.lean) through 1128 leaves nine multipliers at least 531. [Four more cases](Three/BeneluxQuotFinal.lean) fall to the following arguments.

* At [531](Three/BeneluxQuotPure.lean), $V$ is a power of 23 and at least one endpoint is a power of 2, 7 or 19. The orders modulo 59 force adjacent quotients to be 29th powers, violating [the bound on common exponents](Three/BeneluxQuotAdjacent.lean).
* At [587 and 803](Three/BeneluxQuotTwin.lean), $3\mid X$ excludes 3 at the endpoints. The two remaining orders have common factor 293 at 587 and common factor 9 at 803.
* At [827](Three/BeneluxRecipNine.lean), the exponent of 3 in either endpoint quotient is zero or two. The other possible primes, 2 and 23, are nonsquares modulo 5, which divides $X$. Both endpoint quotients would be squares.

For the [next five cases](Three/BeneluxQuotClasses.lean), a center prime $p$ divides $X$. Testing the two endpoint squarefree parts modulo $s$ and $p$ leaves at most two values, 1 and $e$.

| $s$ | $p$ | $e$ |
| ---: | ---: | ---: |
| 849 | 11 | 34 |
| 857 | 3 | 13 |
| 911 | 3 | 19 |
| 965 | 3 | 46 |
| 1019 | 3 | 85 |

Since the endpoints have different squarefree parts, one of them must have part $e$. The center part must be 1 modulo 4 and pass the square tests modulo $s$ and $e$. The kernel checks that these conditions leave no third part. The entire argument bounds the multiplier without enumerating either starting point.

The [order test for three primes](Three/BeneluxQuotEven.lean) excludes $s=1129$. Its successor factors as $2\cdot5\cdot113$. Each prime has even multiplicative order modulo 1129. Since the two endpoint quotients are coprime and greater than one, at least one is a power of just one prime. The congruence modulo $s$ makes that quotient a square. If any of the three primes were absent, both endpoint quotients would be squares.

In particular 113 divides one endpoint quotient, so it divides $x(x+2)$ and $V\equiv1\pmod{113}$. Also $V\equiv1\pmod4$ since $s$ is odd. The center quotient cannot be a square because one endpoint quotient already is. Its squarefree part would have to be 7, 23 or 161, the nontrivial squarefree divisors of $1127=7^2\cdot23$. The first two are impossible modulo 4 and the last is impossible modulo 113. The [residue check](Three/BeneluxQuotRange.lean) excludes 1130 through 1153. This first gives the lower bound 1154.

### A strict gap and five independent numbers

The [simultaneous congruences](Three/BeneluxLiftClasses.lean) for the three squarefree parts give a stronger test. For example, if the parts are $a,b,c$ in order and $U=az^2$, then $2az^2\equiv2\pmod{sbc}$. Every prime of $z$ divides $s+1$. If an odd divisor $M$ of $sbc$ satisfies $p^{2h}\equiv1\pmod M$ for every prime $p\mid s+1$, then $a^h\equiv1\pmod M$. The same argument works for each position, using $s-2$ for the center support.

At [1154](Three/BeneluxLiftEleven.lean), reduction modulo 577 with $h=72$ leaves just 1 and 6 for the center. With $h=288$ it leaves eight endpoint choices. The conditions modulo the prime divisors of the other parts eliminate all triples. Thus [dividing_gap_1155](Three/BeneluxEvenRank.lean) gives $s\ge1155$, or $y-x>577x(x+1)(x+2)$.

For even $s=2(N+1)$ put $M=N/3^{v_3(N)}$. Lean proves [multiplicative independence of $U,V,W,s+1,N$](Three/BeneluxEvenRank.lean) in any of the following cases.

* $3\nmid N$.
* $M\equiv2\pmod3$.
* $M$ is nonsquare and $v_3(N)$ is odd.

The [projection argument](Three/BeneluxRankProjection.lean) uses $\gcd(2N+3,N)\mid3$. Any dependence would equate positive powers of $M$ and $V/3^{v_3(V)}$. The [center equation](Three/BeneluxRankJump.lean) then restricts the square part and the valuation at 3. Independence alone does not exclude a matching triple.

### Excluding two cubes at any two positions

Write $U=y/x$, $V=(y+1)/(x+1)$ and $W=(y+2)/(x+2)$. The [combined result](Three/BeneluxPowerStrong.lean) rules out two cubes among $U,V,W$. It uses two proofs with the same cutoff.

* **Small starts.** For $2\le x<1000$ the [residue certificate](Three/BeneluxLiftTable.lean) excludes the whole dividing case. Write $y+i=(x+i)d_i z_i^2$ with $d_i$ squarefree. The $d_i$ are distinct divisors of their respective smaller entries, and the endpoint divisors are coprime. Every prime of $z_i$ divides $x+i$. For each chosen modulus, the [checker](Three/BeneluxLiftScan.lean) verifies that a set of residues contains $x+i$ and is closed under multiplication by squares of its divisors. Thus it contains $(x+i)z_i^2$. For every allowed triple of classes some modulus precludes the three scaled residues from being consecutive. The [soundness proof](Three/BeneluxLiftSound.lean) covers every $y>x$.
* **Large starts.** If $x\ge1000$, the [cubic obstruction](Three/BeneluxCubeSecond.lean) works without any prime-support hypothesis. Two cubes at positions $i<j$ give $Aa^3+B=Bb^3+A$ with $A=x+i$, $B=x+j$, $A<B\le A+2$ and $1<b<a$. The [spacing calculation](Three/BeneluxCubeSpacing.lean) uses two positive integer corrections to obtain $A^3<4b$.

Here is the approximation argument for the second step. For each $n$, integrate the following derivative between the positive cube roots of $A$ and $B$.

$$
t\left(\frac{(B-t^3)(t^3-A)}{t^3}\right)^n.
$$

The [primitive](Three/BeneluxCubePrimitive.lean) is a finite sum. Its values at the two ends are $P_n(A,B)/\sqrt[3]A$ and $P_n(B,A)/\sqrt[3]B$. The mean value theorem gives the sign of the error and a bound on its size. In particular,

$$
\frac ab < \sqrt[3]{B/A}<\frac{P_n(B,A)}{P_n(A,B)}.
$$

The [coefficient calculation](Three/BeneluxCubeFactor.lean) gives a common positive scale at most $H_n$ making both polynomial values integers. It cancels a common factor at orders 4 through 23. At higher orders $H_n=3^{n+\lfloor n/2\rfloor}$. The scaled difference $bP_n(B,A)-aP_n(A,B)$ is a positive integer, so the [error estimates](Three/BeneluxCubeEstimate.lean) imply

$$
A^n b^2\le 2H_n b^3+2H_n(4B)^n A^n.
$$

At $n=4$, spacing gives $4H_n(4B)^n<b^2$. The estimate then gives $A^n<4H_n b$. Since $64H_n^2 H_{n+1}(4B)^{n+1}\le A^{2n}$, the same strict inequality follows at $n+1$. This is impossible as $n$ grows. The comparison is checked at $A=1000$, $B=1002$ up to order 25 and propagated in steps of two. The ratio $B/A$ can only decrease as the lower cutoff on $A$ increases.

Run `python3 -I benelux-search/dividing.py` from `three` to regenerate and compare all 998 rows. The largest modulus used is 868 at $x=248$. The kernel checks the rows independently of the Python search.

### Which exponents can be shared

Suppose any two quotients are $a^m,b^n$. Then $\gcd(m,n)$ is coprime to 6, by the square and cube exclusions. If $64(y-x)\le x^{11}$ then $\gcd(m,n)=1$. For the latter conclusion it also suffices that $64s\le x^8$.

Indeed, a common exponent $r>1$ gives $Aa^r+B=Bb^r+A$ after renaming the roots. It must be odd and at least five. Put $d=a-b$ and $h=B-A$. The [uniform spacing proof](Three/BeneluxPowerTangent.lean) shows that $(2A+h)rd-h(a+b)$ is a positive even integer. A quadratic lower estimate for $(b+d)^r$ then gives $A^2<2b$. Raising this to the fifth power yields [the gap bound](Three/BeneluxPowerGap.lean) $x^{11}<64(y-x)$.

There is a [residue test](Three/BeneluxPowerResidue.lean) for $r=2,3$ and for every $r>1$ when $64s\le x^8$. At least one endpoint quotient is $d z^r$ with $d>1$ free of $r$th powers and $d\mid(s+1)^{r-1}$. All primes of $z$ divide $s+1$. Some prime $q\mid s+1$ divides neither $dz$ nor $x+1$, and

$$
dz^r\equiv1\pmod s,\qquad 2dz^r\equiv2\pmod{s(x+1)q}.
$$

### Further restrictions for even multipliers

With $s=2(N+1)$, [Pell descent](Three/BeneluxLiftPell.lean) proves $d\mid w,T$ whenever $w^2-(m^2+1)T^2=\pm d^2$ and $d^2+2\le2m$. Combined with period tests, it rules out the following families.

* [Powers of two times prime powers](Three/BeneluxLiftDyadic.lean) give no match for $N=4p^k$ with $p\equiv3,5\pmod8$, or for $N=16p^k$ with $p\equiv5\pmod8$.
* The [balanced case](Three/BeneluxLiftBalance.lean) excludes $N=(p^a q^b)^2$ when the two positive prime powers are each less than twice the other, both primes are 3 or 5 modulo 8, $pq$ is 2 or 3 modulo 5, and $5\mid N+1$. For example, this applies to $p=3,q=11$ and odd $a$ under the balance condition.

The [five-number test](Three/BeneluxRankResult.lean) restricts any nontrivial multiplicative relation among $U,V,W,2N+3,N$. It requires $3\mid N$ and two distinct primes other than 3 dividing $x+1$. One divides both $N$ and $V$, the other neither. Moreover $M=N/3^{v_3(N)}$ must be a square or an odd power $P^j$ with $j\ge5$, $P$ even and $P\equiv1\pmod3$. In the nonsquare case $9216\mid N$, $24\mid x+1$ and $V$ is square. These restrictions concern possible relations. A matching triple can still have five independent numbers.

### When each endpoint has at most one odd prime

The [four-prime bound](#prime-counts-and-simultaneous-divisibility) now excludes all even starts with at most one odd prime at each endpoint. The [earlier proof](Three/BeneluxSquareCorner.lean) used the following additional restrictions, counting distinct primes throughout.

* $8\mid x$.
* Each of $x$ and $x+2$ has at most one odd prime divisor.
* $x+1$ has at most two prime divisors. At least one, say $q$, is 3 or 5 modulo 8.

There is no upper cutoff on either start. For example, the test applies to $1136=2^4\cdot71$, $1137=3\cdot379$, $1138=2\cdot569$.

First, if $y+1$ is square, [the left endpoint needs two odd prime factors](Three/BeneluxOddNeighbor.lean). For example, when $y+1=(2v+1)^2$, we have $y=4v(v+1)$. With at most one odd prime $p$ in $y$, the even member of this consecutive pair is a power of two and the odd member is a power of $p$. An odd prime power greater than 9 adjacent to a power of two is prime. This follows by factoring the sum or difference with 1, separating odd and even exponents. The size bound $4(x+1)^2\le y$ would then give $p>x$, contradicting $p\mid x$.

Now $x+2$ and $y+2$ are both 2 modulo 4 and 1 modulo $q$. Since 2 is a nonsquare modulo $q$, neither is twice a square. Their squarefree parts must therefore coincide. The [two-position obstruction](Three/BeneluxSquareSieve.lean) forces different squarefree parts at the center. But $x+1$ and $y+1$ are both 1 modulo 8. Among the nontrivial squarefree products of the center primes, at most one is 1 modulo 8, since $q$ is 3 or 5 modulo 8. Thus a center is square and it must be the smaller one.

Finally write $x+1=t^2$. Since $x\ge1000$, the two consecutive integers $(t-1)/2,(t+1)/2$ are both greater than 9. Again one is a power of two and the other a prime. Hence $16\mid x$, and neither 3 nor 5 divides $x$. It follows that $3\mid t$ and $5\mid t$ or $5\mid x+2$.

* If $5\mid x+2$, then $x+2=2\cdot5^j$. Reduction modulo 3 forces $j$ odd, contradicting $16\mid x$.
* If $5\mid t$, then $t$ has only primes 3 and 5. One of $t\pm1$ is a power of two. Modulo 15 this forces $t+1=z^2$ with $z$ a power of two. Now $z-1,z+1$ are coprime odd factors of $t$, each greater than 9. Each must be a prime power, again impossible next to a power of two with only the primes 3 and 5 available.

### A separate numerical extension to 10,000

The [Python search](benelux-search/dividing.py) with `--extended` found no surviving classes for $1000\le x<10000$. The Lean certificate for consecutive starts currently stops at 999. Of the 37 starts surviving moduli through 1023 in the extended search, 33 fell to larger moduli using divisors of the entries. The square-center test eliminated the remaining classes at $2648,4568,8408$. Modulus 8541 eliminated the last class at $6768$. The calculation puts no upper bound on $y$.

~~~sh
python3 -I benelux-search/dividing.py --extended
~~~

### Cases and searches for the size tests

* [Equal powers](Three/BeneluxSizeWitness.lean). If either column has equal positive powers, both original tests pass at $(1,0)$. In the classical family $a+2=2^t$, $b+1=(a+1)^2$ one has $S=a/2$, $G(a,b)=a/2$ and $G(a+1,b+1)=a+1$.
* [Power divisibilities](Three/BeneluxSizeWitness.lean). Suppose $b^i\mid a^n$ and $(b+1)^j\mid(a+1)^n$ with $n>0$ and $2i,2j\le n$. Then $S^n<b^{2(n-i-j)}$. Also $S<g^2$ if $2i+j\ge n$ and $S<h^2$ if $i+2j\ge n$. In particular $b\mid a^3$ and $b+1\mid(a+1)^3$ suffice together for the single inequality.
* [Search for a small lower form](Three/BeneluxOrdersCompare.lean). For $a\ge4$, if the first test misses a threshold $T$, it suffices to try $1\le j$, $2^j\le T+1$ and $n\le j$ with $VZ$ smaller than at $(1,0)$. Along $j=0$ [both absolute values increase strictly](Three/BeneluxOrders.lean) with $n$.
* [Search for a small upper form](Three/BeneluxOrdersFinite.lean). A value $|P_{n,j}|\le T$ bounds $n$ explicitly once $j$ is given. If $a$ is even and $v_2(b)\le v_2(a)$, then $2^j\le T$. In general, assume the second column has no equal positive powers. For [two successful choices](Three/BeneluxOrdersSpacing.lean) with $j<j'$ and $4(T+1)\le 2^j$, one has $n<n'$ and $2^j(b-a)<2(j'+1)(b+1)$.
* [A direct gcd test](Three/BeneluxDescentLattice.lean). Two simultaneous congruences and a small nonzero determinant suffice for each comparison of odd gcds. For odd $a$ with $a\mid b$ and $a+1\mid b+1$, a failure $G(a+2,b+2)>G(a,b)$ [forces](Three/BeneluxEdgeRange.lean) $D=(a+2)E$, $E\ge13$ and $p^2q\mid E-1$ with distinct primes $p,q$ and $p\mid a+1$. A [Pell descent](Three/BeneluxEdgeOdd.lean) rules out every $D=(a+2)(1+p^j)$ for such pairs. The [valuation test](Three/BeneluxEdgeJump.lean) also applies with just one dividing column and $D>1$.
* [Explicit bounds for both odd gcd comparisons](Three/BeneluxEdgeBounds.lean). When $a\mid b$ and $a+1\mid b+1$, use $(z,f)=(a,a+2)$ for the first comparison or $(a+1,a-1)$ for the second. The outside odd gcd is at most the inside odd gcd if $8\nmid z$ and $D<19f$, or if $16\nmid z$ and $6D<31f$.

### Finite searches for a fixed pair

Both existence questions in the odd-part criterion admit explicit finite search bounds for **each** Benelux pair $1<a<b$. This does not bound the number of pairs. The upper bound is much too large to enumerate in general.

Write $\ell(s)=\lfloor\log_2 s\rfloor$ for positive integers $s$.

* For [the lower form](Three/BeneluxOrdersLower.lean) take $T=G(a+1,b+1)^2$. If there is a solution, there is one with $j\le\ell(T+1)$ and $n\le\max(1,j)$.
* For [the upper form](Benelux/Orders.lean) take $T=G(a,b)^2$, $L=\ell(a+1)+1$ and $A=L((a+2)(1+2L)+2)$. If there is a solution, there is one satisfying both bounds below.

$$
j\le\max\left(\ell(4(T+1)),2^{2^{78+24A}}\right),\qquad
n(b-a)<(b+1)(\ell(T+1)+1+(j+1)L).
$$

In both searches retain $n,j\ge0$ and $n+j>0$. Equal powers in either column are covered by $(1,0)$.

Here is why the very large upper orders can be excluded. For a large successful order with unequal powers in the second column, [the reduced fraction](Three/BeneluxOrdersBound.lean) satisfies $0<2^j(W-Z)<2Z$ and $W\le 2^{Aj}$. Put $d=W-Z$. Since $W,Z$ are coprime and all their primes divide $a+1$, the primitive sum $d+Z=W$ has radical $R=\operatorname{rad}(dZW)\le d(a+1)$. For $j\ge 2(L+1)$ this forces $R^{2A}<W^{2A-1}$. The [original Project 11 abc estimate](Benelux/ABC.lean) gives the reverse inequality once $W\ge 2^{2^{2^{78+24A}}}$. Now $2^j<2W$ gives the stated cutoff.

### What is proved for the proposed bound

Write $r=\min(R(b),R(b+1))$, $q=\max(R(b),R(b+1))$ and $T=2^{2^{2^{152}}}$.

* [Initial range](Three/BeneluxInitial.lean). Lean proves $F\le r$ for every $b\le 10^9$.
* [Large values](Benelux/Main.lean). Lean proves the stronger conclusion $F\le D<r$ whenever $b^{31}\ge (2T)^{37}$. Thus the set of exceptional pairs is finite.
* [Dependent pairs](Three/BeneluxDependent.lean). If either position has equal positive powers, the pair is in the classical family above. Conversely, each member of that family has matching supports and dependent second entries. In particular $F=1$ whenever either position has at most one prime divisor.
* [Divisible pairs](Three/BeneluxFourth.lean). Suppose $a\mid b$ and $a+1\mid b+1$. If $b\mid a^4$ or $b+1\mid(a+1)^4$, then $b+1=(a+1)^2$ and $F=1$. For $D>1$, the [two quotient conditions](Three/BeneluxDivisible.lean) force one of two primitive $abc$ triples to have quality greater than $265/222$.

The theorem [remaining](Benelux/Range.lean) collects necessary conditions for a violation. In particular both positions have at least two distinct primes and are multiplicatively independent. The verified interval still to investigate is

$$
10^9 < b \qquad\text{and}\qquad b^{31} < (2T)^{37}.
$$

A [separate C++ and Python search](benelux-search/README.md) found no violation through $b=2^{64}-2$. This is computational evidence. The Lean enumeration covers the first billion. The two searches use the [same necessary inequalities](Three/BeneluxSearch.lean). Since $2rqF\mid b-a$ and $F>r$ would give $F\ge r+2$ by oddness,

$$
2r^3<b,\qquad 2r(r+2)q\le b-a.
$$

For $b\le10^9$ this forces $r<794$. For $r>1$ the [Lean computation](Three/BeneluxRows.lean) generates each large entry of that position from $r$ by adding factors of 2 and primes dividing $r$. First it bounds the radical of each possible neighbour $m$. Let $d$ be the product of its prime divisors through 3600. The [wheel calculation](Three/BeneluxWheel.lean) removes their powers using $t=m/\gcd(m,d^{30})$. Since $m<3600^3$, any repeated prime of $t$ would force $t$ to be a perfect square. This gives $dt\le 2R(m)$ for nonsquare $t$ and $d\le 2R(m)$ in general. When the resulting bounds leave an orientation open, Lean enumerates the smaller entry too. The remaining positions must divide each other's thirtieth powers since they are both below $2^{30}$. The proof includes $b+1=1{,}000{,}000{,}001$. The dependent case covers $r=1$.

### Divisibility restrictions on an exception

The [combined arithmetic theorem](Three/BeneluxCases.lean) uses only Mathlib and the elementary proofs. The following exclusions apply at every height.

* If $a\mid b$ and $b+1\mid(a+1)^4$, or $a+1\mid b+1$ and $b\mid a^4$, the [mixed fourth-power theorem](Three/BeneluxMixedFourth.lean) forces $b+1=(a+1)^2$ and $F=1$. This includes the earlier [cubic case](Three/BeneluxMixed.lean).
* If $a\mid b$ and $a+1\mid b+1$, a violation requires **both** $b\nmid a^4$ and $b+1\nmid(a+1)^4$. The [fourth-power argument](Three/BeneluxFourth.lean) reduces the last [quotient case](Three/BeneluxQuartic.lean) to $(D+1)^3-(D+1)+1=7^k$. In the [cubic ring](Three/BeneluxCubic.lean) with $T^3=T+1$, the norm of $x+T$ is $x^3-x+1$. The [unit calculation](Three/BeneluxUnits.lean), [residue tests](Three/BeneluxDigits.lean) and [5-adic argument](Three/BeneluxLift.lean) prove that every integer solution has $k\le1$.
* For any $h>0$ satisfying $b\mid ha^2$ and $b+1\mid h(a+1)^2$, the [multiplier bound](Three/BeneluxMultiplier.lean) gives $b(b+1)D^2\le h(b-a)^2$. Indeed $b\mid hu^2$ and $b+1\mid hv^2$ imply $b(b+1)\mid h(uv)^2$. In particular $F^2\le D^2<h$, so $h\le r^2$ excludes a violation.

#### The mixed fourth-power descent

Use $(u,v)=(a+1,1-b/a)$ in the first orientation and $(u,v)=(-a,1-(b+1)/(a+1))$ in the second. Then $N=u+v-uv$ is $b+1$ or $-b$. Since $N\mid u^4$ and $u+v=u^2(v-1)+(u+1)N$, we have an integer $z$ satisfying $(u+v)^2=zN$.

The [Vieta operation](Three/BeneluxVieta.lean) replaces $(u,v)$ by $(v,z-(z+2)v-u)$. The [descent](Three/BeneluxVietaDescent.lean) reaches a coordinate equal to one or zero for $z>0$ and for $z\le-5$ in the sign range of the proof. When the descent reaches one, the starting pair has the form $u=ts$, $v=tr$, $N=t^4$ with $s$ coprime to $t$. The support condition forces $|s|=1$, hence $u\mid N$.

The [orbit through zero](Three/BeneluxVietaOrbit.lean) factors using $U_0=0$, $U_1=1$, $U_{m+2}=(z+2)U_{m+1}-U_m$. In the branch requiring every prime of $U_m$ to divide $z$, the [doubling identities](Three/BeneluxVietaSequence.lean) and $U_{m+1}-U_m\equiv1\pmod z$ force $m\le2$. [Residue tests](Three/BeneluxVietaPrimes.lean) eliminate the exceptional indices. The [remaining parameters](Three/BeneluxVietaClosure.lean) from $-4$ to $0$ also give $u\mid N$ whenever the support conditions hold. Both smaller entries now divide their partners, and the divisible fourth-power theorem applies.

A square-family pair cannot occur on either side of a three-term match. The remaining larger entry is congruent to 2 modulo its partner, forcing it to be a power of 2. It exceeds 2 but a [square modulo 4](Three/BeneluxTripleMixed.lean) prevents it from being a multiple of 4.

### When both larger entries divide cubes

Suppose $b\mid a^3$ and $b+1\mid(a+1)^3$. The mixed case implies that any violation has **neither** $a\mid b$ nor $a+1\mid b+1$. In this case Lean gives

$$
5 b^3 < a^5,\qquad a\ge 346{,}573.
$$

The [sharper bounds](Three/BeneluxCubicHeight.lean) are

$$
\begin{aligned}
 b^2<89a^3 &\quad\text{or}\quad b^7<13a^{11},\\
 b^2<12900a^3 &\quad\text{or}\quad b^{11}<100a^{17},\\
 b^2<4030000a^3 &\quad\text{or}\quad b^{15}<25a^{23}.
\end{aligned}
$$

All three lines hold. The first two have smaller constants. The third gives $b=O(a^{23/15})$.

If either position $(X,Y)$ also satisfies $Y\mid X^2$, then $Y^4<76X^5$.
The [first step](Three/BeneluxSquareCube.lean) bounds a positive multiple $M$ of $\gcd(X,Y)$ by $3X^2/Y$ in the first orientation, with a corresponding estimate in the second. Since $Y\mid\gcd(X,Y)^2$, the quantities $M^2/Y$ and $MX/Y$ are integers. Using both gives the [second step](Three/BeneluxSquareStep.lean), which works in either orientation for $Y\ge10^9$ without assumptions on prime supports.

For $Y\ge10^6X$ or $Y\ge4\cdot10^{31}$ the [higher degree estimate](Three/BeneluxSquareEleven.lean) is

$$Y^9<800X^{11}.$$

Write $z=X/Y$ and $s=\pm Y/X^2$, using the minus sign when the square occurs second. For $z\le10^{-6}$ the [polynomial identities](Three/BeneluxSquarePoly.lean) and [coefficient bounds](Three/BeneluxSquareCosts.lean) force $z(z^3/s)^2>1/800$. Otherwise the first integer polynomial would vanish, and the second would contradict $|\delta^2+9504\delta-746496|\ge900$ for every integer $\delta$. For larger $z$ the threshold on $Y$ gives the estimate directly.

#### The cubic remainder

Here is how the cubic estimate works. Write $x=a^3/b$, $y=(a+1)^3/(b+1)$, $t=y-x$, $z=3x-(a-1)t$ and $n=9z-t^2$. The [exact identity](Three/BeneluxCubicCaps.lean) is

$$
n b^2(b+1)^2+15a^2b^2+a^6 =
(18a+9)b^3+(12a+8)b^2+(6a^5+15a^4+20a^3)b.
$$

For $a\ge1000$ the elementary estimate $n\ge2$ already implies $b^3<4a^5$, even without matching supports. Matching supports and a decrease in some prime valuation at each position give $n\ge32$. The same identity now gives $5b^3<a^5$. The search bound $b>10^9$ first gives $a>1000$ by $b\le a^3$, then the sharper lower bound on $a$.

To see what forces the remainder up, put $P=\gcd(a,b,x)$ and $Q=\gcd(a+1,b+1,y)$. Both exceed 1, they are coprime, and $n\equiv8\pmod{PQ}$. A [separate argument](Three/BeneluxDescent.lean) rules out equality $n=8$. The values 2 and 14 force $P,Q$ to be 2 and 3 in some order, with $b=P c^3$ and $b+1=Q d^3$. [Reduction modulo 13 and 7](Three/BeneluxThirteen.lean) excludes them.

For $15\le n\le31$ one also has $n\equiv-t^2\pmod 9$. The following possibilities remain after imposing these congruences. The [Lean certificate](Three/BeneluxRemainder.lean) proves the same cube decomposition for the possible values of $P,Q$, then checks the identity in both orders modulo 7 or 19.

| $n$ | Unordered $(P,Q)$ |
|---|---|
| 18 | $(2,5)$ |
| 20 | $(2,3)$ or $(3,4)$ |
| 23 | $(3,5)$ |
| 26 | $(2,3)$ or $(2,9)$ |
| 29 | $(3,7)$ |

For example, cubes modulo 7 are $0,1,-1$. If $n=18$, both consecutive entries would belong to $\{0,2,-2\}$ modulo 7, an impossibility.

#### A square discriminant

Write $A=2a+1$. The identity $27(x+y)=2(n+t^2)+9At$ and the equation
$(x+y)(3A^2+1)-t(A^3+3A)=8xy$ yield a quadratic in $A$. [Completing the square](Three/BeneluxDiscriminant.lean) gives

$$
k^2=M^2+3n(n-288)t^2+n^2(4n-27),
\qquad M=t(2t^2+3n+54),
$$

where $k=|9nA-2t(t^2+n+27)|$. The [integer remainders](Three/BeneluxCancellation.lean) are

$$
u=k-M,\qquad v=4tu-3n(n-288),\qquad w=8u^2+(9n+16200)v.
$$

For $t\ge10n$ the difference of squares first gives $u^2\le4n^2$. The identity

$$
(2t^2+3n+54)v +2u^2=n(46656+2376n-n^2)
$$

then gives $|v|\le n$ and $2t^2v\ge -n^3$. When $t>44n$, a positive $v$ is too large. If $v=0$, the same identity forces $n\le2395$ and $2u^2\ge1150n$, contradicting $|4u|\le n$ from the definition of $v$. Thus $t\le44n$ or $2t^2\le n^3$.

For the second bound, the choice of $16200$ cancels the cubic term in $n$ in the next identity,

$$
(8t^2+9n+16200)w=158630400n^2+3023308800n+4v^2+(258940800+88344n-3n^2)v.
$$

The bounds on $v$ and $v\le3000$ make the right side positive. Using $w\ge1$ yields $8t^2+3n^2v\le262000000n^2$. Combining this with $2t^2v\ge -n^3$ gives $t\le6400n$ or $t^4<n^5$.

For the third bound take $t>2000000n$. Write $r=-v$ locally and form the [fourth integer](Three/BeneluxFourthRemainder.lean)

$$
J=4(n+27072)w-3r^2-158630400r .
$$

The preceding estimates give $n>10^{20}$, $1\le w\le r$ and $10^{12}r\le n$. Multiplying $J$ by $8t^2+9n+16200$ cancels the leading terms. The resulting identity excludes $J>0$. If $J=0$ it gives

$$
(56092455936000-8w)n^2+1070976909312000n+(1129824n+35973849600)w
=(34343481600n+152831619072000+9w)r .
$$

Both the right side and the sum of the lower order terms on the left are less than $n^2$. Hence $w=7011556992000$, and substituting this back contradicts $w\le r$. Thus $J\le-1$, giving $4t^2\le nr^2$. With $2t^2r\le n^3$ this yields $16t^6\le n^7$.

Finally for $a\ge300000$ and $b\ge5000a$, the [conversion to heights](Three/BeneluxCubicHeight.lean) uses $299a^2\le100tb$ and $100nb^3\le601a^5$. Smaller ratios already satisfy $b^2<89a^3$.

### Why large values are excluded

Here is the [elementary step](Three/BeneluxGap.lean). Assume $D\ge r$ and $b>2^{4107}$. At least one of the two primitive equations

$$
1+b=b+1,\qquad D+J=C,\qquad
J=\frac{a(b+1)}{uv},\quad C=\frac{b(a+1)}{uv}
$$

has sum $z$ satisfying $b^{31}\le (2z)^{37}$ and radical of the product strictly less than $z^{31/37}$. For the second equation, $J$ and $C$ are coprime by cancellation of the two gcds and coprimality of consecutive integers.

Write $H=\operatorname{rad}(b(b+1))$ and $Q=\operatorname{rad}(DJC)$. If $H^{37}<(b+1)^{31}$ the first equation works. Otherwise $b^{31}\le H^{37}$. Order the two gcds as $U,V$ so that $U$ corresponds to $r$. Matching supports give $H\le UV$ and $H\le 2rV\le 2DV$. Thus

$$
UH\le2b,\qquad H^2\le2bV,\qquad CH\le b^2,\qquad H\le2C.
$$

The last two use $CUV=b(a+1)$ and $V\le a+1$. In $JC$ all primes of the two entries divided by $U$ already divide $U$. Bounding the remaining entries by their sizes gives

$$
QV^2\le DU(a+1)(b+1)\le bCU,
$$

where the last inequality uses $(b-a)(b+1)\le b^2$. Multiplying these estimates yields $QH^5\le8b^4C$. Now $H^6>2^{111}b^5$ by raising to the 37th power and using $b>2^{4107}$. Hence

$$
Q^{37}H^{191}
\le 2^{111} b^{148} C^{31}(CH)^6
\le 2^{111} b^{160} C^{31}
< H^{191} C^{31}.
$$

This gives the required second equation. The [Project 11 estimate](Benelux/ABC.lean) of Levent Alpöge, an anonymous collaborator and Claude precludes either such equation for $z\ge T$. Indeed for $x+y=z$ positive and primitive, the logarithmic defect $\log z-\log\operatorname{rad}(xyz)$ is at most $12\log z/(152-78)=(6/37)\log z$ there. This proves the upper limit on $b$. The threshold is much larger than the separate upper bound for three consecutive positions.

## The published bound and the refinement

Theorem 1 and Corollary 2 of [justin’s preprint](https://hexagonmath.org/2612.05329v1) (December 21, 2026) give the exponent $31{,}403{,}743$.
The [original cutoff](Three/Cutoff/Main.lean) and [its independent statements](Three/Cutoff/Reference.lean) are included here.
The exponent $214{,}723$ is a refinement developed in this Lean project.
Both arguments use the work of Levent Alpöge, an anonymous collaborator and Claude.
Both prove the required instance of the length comparison.

The common argument factors $N^3-N$ into [three factors](Three/Blocks/Binary.lean) and represents the target using [a polynomial graph](Three/Bridge/GraphMap.lean) in length-two Witt coordinates.
[Interpolation](Three/Bridge/Interpolate.lean) gives an upper estimate and [a simultaneous witness](Three/Simultaneous/Witness.lean) gives a lower estimate.
[The rule](Three/Rule/Setup.lean) packages these estimates for comparison.
[The volume argument](Three/Volume/Paper.lean) and [the arithmetic construction](Three/Cutoff/Ready.lean) prove the comparison at the scales used in the [preprint](https://hexagonmath.org/pdf/2612.05329v1).

### How the exponent decreases

The two-scale proof on [the December 26 revision](https://github.com/troyjlee/erdos-woods/tree/073284a02eaf554c34bcde589c6c72d1895c120d/three/Three/Decoupled) and the [single-interval proof](https://github.com/troyjlee/erdos-woods/tree/45917368e1a895a370a2264501ca7beace646bc8/three) control different parts of the comparison. Here they work together. The single interval reduces the height needed to construct the levels. Separate scales for the ramp and the Gaussian coupling reduce the precision needed in the lattice comparison.

The earlier proofs use $\ln N<(9/16)\,2^E$ for the larger middle term $N=y+1$. The coefficient is $7/15$ at exponent $215{,}737$, $5/13$ at $215{,}455$ and $7/12$ at $214{,}723$. The last column records the decrease from the preceding row. Accounting for the coefficient as well, the new upper limit on $\ln N$ is $(5/4)2^{-1014}$ times the limit at $215{,}737$.

| Change | $E$ | Decrease |
|---|---:|---:|
| [Earlier single-interval bound](https://github.com/troyjlee/erdos-woods/blob/be7853377b90d90e157db979870067fce1213533/Interval.lean#L16-L18) | 219,898 | |
| [Weight 43 and a smaller interpolation grid](https://github.com/troyjlee/erdos-woods/blob/7207f5ee6f5676d96f720a72df305be5636a65f8/Interval.lean#L16-L18) | 219,299 | 599 |
| [Common simplex, paired rows and a smaller height allowance](https://github.com/troyjlee/erdos-woods/blob/e84c6f14f0f8de546e6c9c7b6496bbbca3c18194/Interval.lean#L16-L18) | 218,748 | 551 |
| [One-coordinate correction, integrated estimates and delayed ramp](https://github.com/troyjlee/erdos-woods/blob/9c097924766f149fc33dc3201b2d091015f3bf8c/Interval.lean#L16-L18) | 217,245 | 1,503 |
| [Seventeen widths for sixteen displacements](https://github.com/troyjlee/erdos-woods/blob/76d25e13186d0d6c8105170e28cabda84c61873a/Interval.lean#L16-L18) | 216,220 | 1,025 |
| [Relative Gaussian error, later ramp and fifth-power logarithmic factor](https://github.com/troyjlee/erdos-woods/blob/91f506bb6718e958f2e1ebae319936b764764550/Interval.lean#L16-L18) | 216,053 | 167 |
| [Holding V fixed on the first base line](https://github.com/troyjlee/erdos-woods/blob/433a7d3031f753998f0e8a22c082a549a68670f1/Interval.lean#L16-L18) | 215,967 | 86 |
| [Eight rows of subset sums and a narrower comparison window](https://github.com/troyjlee/erdos-woods/blob/6e0a3676b23714f25abd6c58e4a12aeede97ce26/Interval.lean#L16-L18) | 215,858 | 109 |
| [Matched Gaussian quantiles, revised window and smaller height allowance](https://github.com/troyjlee/erdos-woods/blob/119c772e499f94656664fef9e2fb837b1c01d54f/Interval.lean#L16-L18) | 215,737 | 121 |
| [Projected polynomial degrees and separate errors for repeated queries](https://github.com/troyjlee/erdos-woods/blob/e37d07ecf0054827f215dfb9cb960dc2ec427333/Interval.lean#L16-L18) | 215,455 | 282 |
| [Four periods, smaller seed height and one-sided comparison](Three/MeanScale/Main.lean) | 214,723 | 732 |

#### The arithmetic construction

The [eight rows](Three/Blocks/BinaryParts.lean) use the seven nonempty subset sums of $(1,a,b)$ to write each prime exponent $e$. For $e\ge 1$, the weighted mean number of summands is at most $1+(113106/10^6)(e-1)$. For a row of period $m$, the [table](Three/Blocks/BinaryParts.lean) covers the first $5m$ exponents. Once $e\ge4m$, it reduces $e$ to $4m+(e\bmod m)$ and uses copies of the largest denomination for the difference. Keeping four full periods improves the count for large denominations. Lean checks the weighted sum directly below $2500$ and applies a linear bound from that point on. The two new rows $(1,4,22)$ and $(1,4,24)$ increase the third grid degree from $37$ to $49$. The extra repeated factors pay for this increase and improve the final bound.

**How far can reweighting go?** The [catalogue theorem](Three/Blocks/Catalogue.lean) proves that $113106$ is the least whole number of parts per million for this bound. It allows any finite set of rows $(1,a,b)$ with $1\le a<b\le24$, arbitrary nonnegative real weights summing to one, and a fresh decomposition for each exponent. In particular adding rows in this range cannot get the slope down to $113105/10^6$.

If a row uses $n(e)$ subset sums, the multiplicities satisfy $e=x+ay+bz$ with $x,y,z\le n(e)$. At each of the first seven exponents below, Lean tries all $z\le e/b$. For $r=e-bz$, it bounds $n(e)$ below by the maximum of $z$, $\lceil r/(a+1)\rceil$ and $r\bmod a$. At the last exponent it uses $e\le(1+a+b)n(e)$.

| $e$ | 2 | 4 | 7 | 8 | 15 | 22 | 29 | 81995761 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $c_e$ | 8932538 | 6358302 | 106981 | 1940064 | 628474 | 97020 | 89320 | 1 |

For every row, $\sum_e c_e n(e)\ge33711731$. Averaging preserves this inequality. Since $\sum_e c_e=18152700$ and $\sum_e c_e(e-1)=137562554$, a mean bounded by $1+p(e-1)/10^6$ forces

$$p\ge\frac{15559031\cdot10^6}{137562554}>113105.$$

The eight rows attain $p=113106$. This proves optimality at the chosen precision for the multiplicity estimate. It leaves open improvements to the exponent from other steps.

The [height budget](Three/Window/Budget.lean) uses $J=(1000000/999994)\ln U$, where $U$ is the repeated divisor from the chosen row. In particular $J\ge(1773420/999994)\ln N$.

[Orthogonality](Three/Residue/NormalShift.lean) and the [projection formula](Three/Residue/FlatProject.lean) allow independent thinning of the summands. The [moment recurrence](Three/Residue/Moments.lean) and the [192nd moment estimate](Three/Residue/Accuracy.lean) let both projections use [the same number of samples](Three/Residue/Sampling.lean), $\lceil\lambda^3/t^4\rceil$. The [residue construction](Three/Residue/MaxLog.lean) needs one angular label.

The [interval](Three/Levels/Joint.lean) has frequency parameter $\lambda=(7071/10000)t^{41}$ and the level has scale $\Lambda=\lceil t^{40}\rceil$. This choice puts the two [variance parameters](Three/Levels/Accuracy.lean), after division by $\Lambda^2$, between $3749/10000$ and $3751/10000$. These are exactly the bounds required by [the two-scale frame](Three/Decoupled/Frame.lean). The [weighted lift](Three/Levels/Initial.lean) gives both the original row estimate and a tighter estimate for mass at most 16. In the latter case the extra height is at most $66\Lambda^2J/t$.

On a band $(a,b)$ the [integrated squared error](Three/Residue/MeasureBand.lean) satisfies

$$\int_a^b (\mu-a)^2\,\frac{d\mu}{\mu}
\le \frac{(b-a)^3}{3a}\le\frac{9}{64}\eta^3 b^2.$$

The [measured profile](Three/Residue/MeasureProfile.lean) keeps this bound through the construction. At length two the frequency cap $(7072/10000)t^{41}$ gives a [discrepancy](Three/Levels/Budget.lean) of at most $(376/1000)\Lambda/t^2$.

#### Interpolation and the two error scales

The [grid](Three/Bridge/Grid.lean) uses degrees $3,9,49,11,89,1$. We interpolate the last parameter first. This lets us [hold $V$ fixed](Three/Bridge/Recenter.lean) while varying the first base parameter. The identity $S^{10}T+WV=1$ gives the same $T$ modulo $p^2$ since $S$ is a unit. The degree on this line drops from $12$ to $9$, cutting the factor $2d-1$ from $23$ to $17$. The [interpolation proof](Three/Bridge/Interpolate.lean) divides the available order into ten shares. Four directions take two shares each. The final coordinate and the [reciprocal direction](Three/Bridge/Reciprocal.lean) take one apiece. For the four long directions, a nonzero [Sylvester determinant](Three/Bridge/SylvesterEstimate.lean) gives an edge bound of $(2d-1)(432275+1)^2$ at degree $d$. The remaining two directions use $864550$ and $1729099$ points.

The [auxiliary polynomial](Three/Orders/Scaled.lean) has order $10^6$ and degree at most $1704972$ in its second variable. Lean counts the coefficients by summing two arithmetic progressions symbolically. The [unit identity](Three/Blocks/BinaryUnit.lean) $S^{10}T+WV=1$ clears ten powers of the denominator per step. The [clearing argument](Three/Simultaneous/Clear.lean) then gives order $999999p$ at degree at most $228986778p$. The two Witt coordinates of the quotient $Y/S^{43}$ require denominator degrees $43$ and $44p$. Together with the weights in the [coefficient count](Three/Orders/Scaled.lean), this choice reduces the degree of the cleared witness and the number of samples in the fifth direction. The bounds for $p$ and $L$ in this calculation are $2^{60}$, covered by the existing threshold $2^{228}$.

The [balanced expressions](Three/Charts/Split.lean) share the outer boundary and account separately for the upper, lower and reduction errors. The [prime lift](Three/Decoupled/Lift.lean), [Gaussian coupling](Three/Decoupled/Coupling.lean) and [arithmetic queries](Three/Decoupled/Queries.lean) allow different parameters for the ramp and fine steps. The [numerical certificate](Three/Decoupled/Numbers.lean) uses

$$Q=(1788654\cdot 2^{77})^2,\qquad
\varepsilon_{\rm step}=\frac{4932068397464333222115811781477581983858267863278688155991040}{2^{4532}},\qquad
t_{\min}=151533\cdot 2^{2150}.$$

The [paired construction](Three/Decoupled/Orbit.lean) follows two rows through the doublings. One respects the prescribed coordinates. The other doubles independently, multiplying its centered norm by $\sqrt 2$ at each step. A permutation matches their residue approximations. This lets the [prime lift](Three/Decoupled/Lift.lean) compare the norms once at the end, paying twice the final discrepancy.

Write $u_0=2813/(10000\,Q^{11/2})$. The [second ramp](Three/Decoupled/Half.lean) starts at $(0,0)$ and has weights $(1,i-1)$ for $i\ge1$. Its pairing at the last step is $2i-1$. The [terminal estimate](Three/Decoupled/Terminal.lean) accounts for the missing unit on at most five coordinates of order one. The [choice of a level](Three/Decoupled/Queries.lean) now starts below the target by $12051$ times the product of the spread, $u_0$ and the row scale. The averaging range uses $12050$ times that product. Every selected level stays below its target. In the [comparison of the main expression](Three/Charts/Split.lean), only the error in that direction is needed. For repeated terms the directed error is bounded by $Q^{-22}+Q^{-60}\le u_0/500$. The two-sided bound $4821u_0$ still applies to the smaller correction terms.

The [paired Gaussian estimate](Three/Decoupled/Coupling.lean) uses a smaller radius for the two singleton rows. The upper, lower and additive query allowances in units of $u_0$ are $85/100000$, $354/100000$ and $1/100000$. For $n$ grid points, the part of the error linear in $n$ before division by $18/125$ is $n(66\cdot85+9\cdot354+33)u_0/100000$.

The [threshold comparison](Three/Decoupled/Trim.lean) sums the two directions of crossing over 250 radii with weights $2i+1$. The [fine query](Three/Decoupled/Direct.lean) compares the Gaussians at a matched quantile, then changes the scale. This makes the loss at a common quantile quadratic in the distance. The [scale estimate](Three/Decoupled/ScaleShift.lean) uses $|z|\varphi(z)\le 1/4$ for the standard normal density $\varphi$. The [weighted Cauchy–Schwarz bound](Three/Decoupled/Coupling.lean) counts eleven coordinates with weight one and five with weight one half, giving $27/2$.

#### The polynomial tests and the Gaussian volume

The axis $W$ contributes one of the sixteen coordinates. In the [upper test](Three/Volume/Upper.lean) the restriction to this axis loses at most $15e/16$ before rescaling. The [lower test](Three/Volume/Coefficients.lean) only has to cover the one coordinate on $W$. It recovers $15e/16$ of the previous allowance. In the [bound at the origin](Three/Window/Lower.lean) the amount added to the [price](Three/Window/Numbers.lean) is therefore $(2.0002-15/16)e=1.0627e$. The [adjusted graph](Three/Window/Graph.lean) checks the width of each atom directly. This allows a grid order of $1.95979e$ and leaves $0.89719e$ for interpolation. The cost of reversing the adjustment is $e/(1-e)\le1.000013e$.

Reserving the second coordinate of $X_0$ for the last depth-one shift gives [twelve free coordinates](Three/Window/Envelope.lean). The sum of all sixteen lattice displacements is at most $17\Delta-96$. The [lower polynomial test](Three/Simplex/Lower.lean) subtracts $\Delta-6$ in each coordinate, leaving at most $\Delta$. This lets the [multiplier](Three/Volume/Window.lean) use $(17/16)e$ plus a margin of $e/10000$. The [initial value](Three/Window/Graph.lean) stays positive after rounding. For proper subsets the proof keeps the previous threshold.

In particular, the second coordinates of $S$ and $Y$ must each cover one width. The [projected bounds](Three/Window/Inputs.lean) leave at most sixteen widths outside $S$ and fifteen outside both $S$ and $Y$. We [truncate the local inverse](Three/Volume/Jets.lean) in translated coordinates. Each truncation preserves the earlier degree bounds, and the discarded terms vanish to the order needed by the [coefficient comparison](Three/Volume/Coefficients.lean).

Let $a=394716/30100000$. The [weighted degree](Three/Window/Projections.lean) is $a$ times the total degree, plus $42a$ times the degree outside $S$, plus $(1-43a)$ times the degree outside both $S$ and $Y$. With the rounding margin, the multiplier now costs at most

$$\left(a\frac{17}{16}+42a+(1-43a)\frac{15}{16}+\frac{1}{10000}\right)e < 0.973663e.$$

Four displacements must each cover a full width. This leaves thirteen widths for the remaining sum. After a [change of variables](Three/Simplex/Pool.lean), four coordinates vary independently in intervals. The other 28 form a simplex with twelve coordinate cuts. Its [normalized volume](Three/Simplex/Clipped.lean) is

$$\frac{1}{28!}\sum_{i=0}^{12}(-1)^i{12\choose i}(13-i)^{28}.$$

The previous simplex had side length $28$ in units of one width. Lean [proves](Three/Simplex/Cover.lean) that after rescaling the widths by $32/17$ to compare at a fixed multiplier budget, the new volume factor is more than $36$ times the old one. The [volume estimate](Three/Window/Scale.lean) uses $D=7698451$ and the [comparison](Three/Window/Comparison.lean) uses $e=1/77563$. The [degree estimate](Three/Volume/Movement.lean) bounds the rounding cost by $e/1000000$. The [single-scale calculation](Three/Window/Height.lean) also remains available at exponent $251732$.

The [window](Three/Window/Scale.lean) has normalized widths $18/125$ and $1/8618112$. After the [five Gaussian tail bounds](Three/Simplex/Tilt.lean), at least $18062/10^6$ of the unshifted mass remains before the additive rounding cost. The [graph comparison](Three/Window/Comparison.lean) allows an error of $(76472/1000000)e$.

The [covariance calculation](Three/Decoupled/Relative.lean) bounds the error standard deviation by $0.434\,\sigma_{\rm row}/t^2$ for a row of standard deviation $\sigma_{\rm row}$. The [numerical check](Three/Decoupled/Numbers.lean) requires $28.5\cdot0.434/t^2\le 0.757\,\varepsilon_{\rm step}$. For a row of mass $W\le16$ at scale $L$, the [representative error](Three/Levels/Initial.lean) is at most $(7.08 L/t^3)\max(1,W)$.

#### From the height to the exponent

The [scaled construction](Three/Arithmetic/Scaled.lean) needs $t^{99} B(J)\le J$, with

$$Z=2\ln J+4,\qquad B(J)=4\cdot 10^{23} Z^5.$$

[Row zero is exact](Three/Residue/Intervals.lean). The two other rows have different roles. The construction repeatedly uses row one, while it needs the initial approximation to row two only once. The [row tolerances](Three/Residue/IntervalScale.lean) are

$$\delta_1=\frac{1}{20 Z t^4},\qquad
\delta_2=\frac{49}{5t^4},\qquad
\delta_{\rm step}=\frac{1}{200 Z^2t^4}.$$

The [two upper towers](Three/Residue/First.lean) share the [starting precision](Three/Residue/Short.lean) $\varepsilon=3/(4t^{20})$ and the same lower tower. The [transfer](Three/Residue/Intervals.lean) adds $\delta_1$ to the starting errors. The [singleton lift](Three/Levels/Lift.lean) absorbs a total error of $10/t^4$.

Write $P=21Z$. The [clipping estimate](Three/Residue/Clip.lean) uses moment index $\lceil 3P/10\rceil$ to bound the tail at $1.3\sqrt P$ standard deviations. The [entropy bound](Three/Residue/Seed.lean) permits amplitude $A=225\sqrt P$. The [interpolation step](Three/Residue/Reserve.lean) uses a mesh of $6A/\varepsilon$ and order $\lceil 69\cdot10^6\lambda Z/t\rceil$. The iteration count and the interpolation order each save one power of $Z$.

Two [shears followed by projection](Three/Residue/Shear.lean) eliminate the independent input $D+F$ from the comparison with $F$. At row tolerance $\delta$ the [construction](Three/Residue/Short.lean) uses $\rho=5\delta^{-2}$. A [common projection](Three/Residue/Quiet.lean) bounds the distance between nearby representatives without carrying forward the previous rounding errors. This brings the angular amplification down to $65\delta^{-2}$. The degree and height use $50\delta^{-2}$.

The [starting step](Three/Residue/Start.lean) also keeps separate margins for the signal at the three stages. In units of the current error these are $3$, $7/4$ and $1$. Each transition satisfies $7s_i+3/5\le13s_{i+1}$. This lets the construction use the smaller amplitude above.

The [terminal lift](Three/Residue/Terminal.lean) uses $R=15\cdot10^{23}\lambda^3 t^{14}Z^2$. Each extension reserves $4R$, and row two receives an extra $Z^3R$ once. The [height recurrence](Three/Residue/IntervalScale.lean) bounds the total by $1.01 Z^3R$. Since $0.70t^{41}\le\lambda\le0.71t^{41}$, this is at most $(22/4)\cdot10^{23}t^{137}Z^5$. The [level construction](Three/Levels/Assemble.lean) and [height estimate](Three/Arithmetic/Scaled.lean) give the coefficient $4\cdot10^{23}$ in $B(J)$. The initial setup still has a separate requirement involving $Z^{72}$.

Set $T=t_{\min}$ and $B_0=4\cdot10^{23}\cdot298000^5$. The bound $T\le 2^{2168}$ and the inequality $T/B_0\ge 2^{1860}$ give $2\ln(T^{99}B_0)+4\le 429880\ln 2+4<298000$. The [numerical certificate](Three/Decoupled/Criterion.lean) checks the single integer inequality

$$1000\cdot 151533^{99}\cdot B_0 \le 1034\cdot 2^{1873}.$$

The integer $1873$ is minimal for this particular inequality with these fixed parameters. The following Python check uses only integer arithmetic.

~~~python
B0 = 4 * 10**23 * 298000**5
a = 1000 * 151533**99 * B0
j = ((a - 1) // 1034).bit_length()
assert j == 1873 and 2150 * 99 + j == 214723
~~~

If $\ln N\ge (7/12)\,2^{214723}$, then $J\ge(1034/1000)\,2^{214723}$ by the height budget. Since $1873+2150\cdot 99=214723$, the certificate gives $T^{99}B_0\le J$. Take $t^{100}=(T/B_0)J$, so $t\ge T$. For all such $t$ the [growth estimate](Three/Arithmetic/Scaled.lean) gives

$$Z\le 298000+200\ln(t/T)\le 298000(t/T)^{1/72}.$$

It follows that $B(J)\le B_0(t/T)$ and hence $t^{99}B(J)\le J$. The radical inequality at this height rules out a match. Finally, $7/12<\ln 2$, so the [integer bound](Three/MeanScale/Main.lean) uses the same exponent $214723$.

#### What limits this certificate

The [numerical lower bound](Three/Decoupled/Certificate.lean) fixes the current $\varepsilon_{\rm step}$ and the fine-query inequality in [Numbers](Three/Decoupled/Numbers.lean). Every real scale $t$ meeting this inequality is strictly greater than $151532\cdot2^{2150}$. Consequently $t^{99}B_0>(3/2)\,2^{214722}$, even before rounding $t$ to the grid. Lowering the exponent again requires improving an input to these inequalities or changing the argument. This calculation gives no lower bound on the size of an Erdős–Woods counterexample.

To check the two adjacent values directly, cancel the common scale in the fine-query inequality and write it as

$$3\cdot260190^2\le 6780^2 t^6\varepsilon_{\rm step}^3.$$

The following checks use the same $B_0$ as above. The first locates the threshold between consecutive grid points. The second checks the height at the smaller one.

~~~python
eps_num = 4932068397464333222115811781477581983858267863278688155991040
lhs = 3 * 260190**2 * 2**(3 * 4532 - 6 * 2150)
rhs = 6780**2 * eps_num**3
assert rhs * 151532**6 < lhs <= rhs * 151533**6
assert 2 * 151532**99 * B0 > 3 * 2**(214722 - 2150 * 99)
~~~

## Specialization of Project 11

The [readable edition by Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups) helps locate the corresponding arguments. This build uses the original module names. It applies explicitly checked edits to thirty-eight modules in an isolated copy of the original Lean sources. The input checkout is untouched. The exact replacements and the individual input hashes are in `profile_sources.py`.

* `P.M44363` uses the factor height condition required by `P.M72925`. The [fixed](Three/Rule/Admissible.lean) and [variable](Three/Window/Budget.lean) height arguments both bound each factor’s logarithmic height by $J$.
* `P.M32193`, `P.M13860` and `P.M56624` separate the raw frequency cap $t\Lambda$ from the effective scale $\Lambda$. [The entropy estimate](Three/Levels/Entropy.lean) uses the square-root bound $1/(4t^7)$ to offset the extra factor of $t$.
* In `P.M11504` the two mesh approximations come from the same Gaussian construction. The Gram identities show that the difference itself is Gaussian. `P.M62188` and `P.M06879` preserve this relation when passing to the [two levels](Three/Levels/Assemble.lean). No independence assumption is needed.
* `P.M14276`, `P.M20073` and `P.M88351` keep the direct comparison available and add a comparison that uses this Gaussian error. With at most $22$ labels the weight is at most $44$. The [new bound](Three/Cutoff/Solution.lean) $792\cdot256D\le\Lambda/Q^{22}$ on the mesh error $D$ ensures a threshold margin $r=\Lambda/(18Q^{22})$ at least $256$ times the Gaussian error in $L^2$. Since $Q\le 2^{960}$, the Chernoff estimate $\exp(-256^2/2)$ bounds each tail by $1/(12Q^{22})$. The remaining error is bounded by $2\Lambda/(512Q^{33})$ in $L^2$. The two tail bounds, the second moment estimate and the Gaussian density bound together cost at most $(1/6+1/8+2/3)Q^{-22}<Q^{-22}$.
* The [test sizes](Three/Cutoff/GridSizes.lean) use spacing $J/Q^{11}$. The corresponding adjustments are in `P.M42109`, `P.M74046`, `P.M78515`, `P.M90801` and `P.M93290`. [The label count](Three/WeightsLift/Bounds.lean) bounds the number of columns by $25Q^{11}$ and the mass of large rows by $106Q^{22}$. Their [distance error](Three/Levels/Weights.lean) is at most $\Lambda/(512Q^{11})$. For mass at most $106$ the [initial row](Three/Levels/Initial.lean) has distance error $\Lambda/(512Q^{33})$ and height error $\Lambda^2 J/Q^{10}$. In particular $22+11=33$.
* The number of steps in `P.M78515` is at most $22(Q^{11}+1)\le 44 Q^{11}\le 512Q^{11}/9$. For the accumulated displacement, `P.M38777` uses $(512Q^{11}/9)(9\Lambda/(512Q^{11}))=\Lambda$. The remaining terms still fit the local estimate.
* The [extension grid](Three/Residue/ShortGrid.lean) uses $\lceil t^5/256\rceil$ slots. The [quadratic estimate](Three/Residue/Quadratic.lean) bounds the largest quadratic contribution by $11/(8t)$ times the main term. This gives a [relative height loss](Three/Residue/HeightLaw.lean) of $4/t$. The [row calculation](Three/Levels/Weights.lean) uses $65536Q^{10}\le t$. The condition $637^3 Q^{33}\le t^3$ gives $637Q^{11}\le t$, enough for this estimate. [The displacement bound](Three/Cutoff/Solution.lean) follows from $1584\cdot256<637^2$. The coefficient in the [frame](Three/Levels/Frame.lean) is $2000$, so the logarithmic error is covered by $4000Q^{60}\le t^6\le J^{1/16}$. The [translation error](Three/Levels/NodeBounds.lean) needs only $200\cdot512^2 Q^{66}$ nodes.
* [The frame](Three/Levels/Frame.lean) allows rank $R=\lfloor\sqrt J\,t^6\rfloor$. The [rank estimate](Three/Levels/Powers.lean) uses $Q^{60}\le t^6$ and $t^{49}\le\sqrt J$. For the level coefficient $c$, [the validity proof](Three/Cutoff/Valid.lean) checks $c R\ln(2R)\le J/Q^{60}$ and $2cR^2\le J^2$. The first inequality controls the entropy and the second controls the height. `P.M14276`, `P.M93290`, `P.M96521`, `P.M38777`, `P.M86149` and `P.M19756` separate the two uses. The original quadratic condition remains available for `P.M20073`.
* `P.M44105`, `P.M54083` and `P.M04019` use this precision for positive translations, prime powers and negative translations. `P.M97351` records the bounds and the label count. [The construction](Three/Cutoff/Ideal.lean) supplies the required representatives. `P.M70656`, `P.M98575` and `P.M99090` use the small rows.
* `P.M17789`, `P.M38777`, `P.M21430`, `P.M61457` and `P.M79862` propagate the distance bounds through the prime selection argument. `P.M92248`, `P.M98938`, `P.M39455` and `P.M24522` pass the label count through the construction.
* For the separate single-scale calculation, write $B=2^{96}$ and $L=B\cdot9\cdot19(1+\lfloor\log_2 Q\rfloor)$. For $Q\ge 2^{228}$, Lean proves $38L^2\le Q$. The norm estimate in `P.M60317` and `P.M38777` uses $n\le 2$ and at most $22$ labels to bound the Lipschitz constant by $Q^6\Lambda J/L$. The smaller summand is bounded by an eighth of the larger one in the estimate of the norm. After absorbing the logarithmic loss, `P.M19756` keeps a factor $1/B$. The [row estimates](Three/MeanScale/MatrixError.lean) track errors $\Lambda/(B^2Q^i)$ for $i=9,10$. This lets the [averaging argument](Three/MeanScale/Mean.lean) use a width smaller by a factor of $B$. The proofs in `P.M72146`, `P.M86149`, `P.M11911` and `P.M40186` use local error $Q^{-22}$, and [the fractional estimate](Three/MeanScale/Evaluation.lean) gives radius $2/(Q^{10}\sqrt{Q})$ for a row of weight at most $Q$.

Lean rebuilds the downstream proofs. The target statements use only Mathlib definitions and are checked separately.

## Rebuild and verify

To check only the elementary Benelux results, use Lean v4.34.1 through Elan. From the repository root run

~~~sh
cd three
lake exe cache get
LEAN_NUM_THREADS=4 lake build Three.BeneluxBilateral Three.BeneluxCases Three.BeneluxScanExclusion Three.MeanScale.Reference
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-pairs
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-43
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-44
~~~

This uses only Mathlib and its dependencies. Each command replays its own proof dependencies from an empty kernel.

| Command argument | Statements | Scope |
| --- | ---: | --- |
| `benelux` | 95 | Initial range, divisibility cases, [combined restrictions](Three/BeneluxCases.lean) and [three prime witnesses](Three/BeneluxTriplePrimes.lean) |
| `benelux-pairs` | 290 | Overlapping pairs, Pell equations, reduced gaps, quotient powers and residue certificates |
| `benelux-43` | 2 | Exclusion of the common reverse power 43 and its prime valuation consequence |
| `benelux-44` | 11 | Height, prime multiplicity and reciprocity restrictions |

### Rebuild the three-term upper bound

The project includes 2,509 original Project 11 modules. The three-term estimate uses 2,359 of them. The full set serves the separate Benelux build below.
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
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean certificate
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean catalogue
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-pairs
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-43
lake env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-44
~~~

The build checks [the six original statements](Three/Cutoff/Tests.lean) and [the six refined statements](Three/MeanScale/Tests.lean). Each verifier, [original](Three/Cutoff/Verify.lean) or [refined](Three/MeanScale/Verify.lean), loads the statements and proof separately, compares shared declarations, rejects unsafe or partial dependencies, and checks the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. It replays the transitive dependencies from an empty kernel, then asks that kernel to accept each theorem at its independent type. Each of the first two commands for the verifiers reports six checks. The `certificate` command checks the numerical lower bound at the stated rational tolerance. The `catalogue` command checks the optimal slope. Their [independent statements](Three/MeanScale/Reference.lean) include the full tolerance and the conditions on the multiplicities. The `benelux` command checks ninety-five statements, including the conditional reduction, the classifications, the initial range and the restrictions on both valuations and sizes. The `benelux-pairs` command checks 290 statements without exponent caps, including the conditional reduction. The `benelux-43` and `benelux-44` commands check two and eleven further statements, respectively. Both the source build and kernel replay can take substantial time.

After building the lower bound as well, the [combined verification](../README.md#three-consecutive-integers) checks eleven statements, including four finite reductions for the size tests.

### Rebuild the large-height Benelux proof

From `three/` with the Mathlib cache available, run

~~~sh
LEAN_NUM_THREADS=3 lake -f lakefile.benelux.toml build
lake -f lakefile.benelux.toml env lean -j2 -s65536 --run Three/MeanScale/Verify.lean benelux-large
~~~

This [separate build](lakefile.benelux.toml) uses the unmodified Project 11 theorem [w439130.w319647](vendor/project-11/src/P/M51623.lean). It writes to `.lake/benelux-build`. The default build uses the specialized sources for the three-term estimate. Keep the two sets of compiled Project 11 modules separate.

The verifier checks fourteen [independent statements](Benelux/Reference.lean), including the strict bound on the reduced gap, finiteness, the combined restrictions, the upper order cutoff and the relaxed size test at large height. The pair height cutoff is written with a symbolic integer parameter $n\ge152$ to avoid evaluating the power tower. Taking $n=152$ gives the bound above.
