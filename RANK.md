# A rank-deficit estimate for Erdos #41

**Working proof, not formalized.** For every infinite B3 set (unique unordered
triple sums, repetitions allowed), the lower limit of $A(N)/N^{1/3}$ is
strictly less than $1.133$. This does not prove that it is zero.

Compare [the verified 1.1345 bound](https://erdosproblemaday.com/submission/28xhjc).
We use [Voskresenskii's asymmetric harmonic and rank-kernel method](https://github.com/patators-commits/erdos-41-1191-densities)
with penalty ratio 1/4. The refinement here is to charge changes of sign
against the mean deficit from a cubic rank envelope. The same mean controls
the near-diagonal kernel. Priority has not been established.

## 1. A single mean for all ranks

Translate the minimum to zero and enumerate the remaining elements as $a_i$,
$i\ge1$. This does not affect the liminf. Let $m>0$ be strictly below it
(otherwise the zero case needs no proof). Put $b(t)=m^3 a_{\lfloor t\rfloor}$
for $t\ge1$, zero below 1. Then $r(t)=b(t)/t^3$ is eventually at most 1
(apply the counting bound at $a_i$), bounded, and bounded away from zero
for large $t$ by counting $\binom{i+2}3$ distinct sums up to $3a_i$.
Along a subsequence $R\to\infty$ let the mean of $r(t)$ under $dt/(t\log R)$
on $[1,R]$ converge to $a\in(0,1]$. For every fixed $w\in(0,1]$, $r(wt)$
has the same limiting mean: the shifted end intervals have bounded log length.

On $0<x<y<1$ set $X=b(tx)/t^3,Y=b(ty)/t^3,Z=b(t)/t^3$, $d=Z-Y$ and $z=X-d$.
Use only ranks $1\le\lfloor tx\rfloor<\lfloor ty\rfloor<\lfloor t\rfloor$,
setting the integrand to zero otherwise. Write $P(z)=1/z$ for positive $z$
and $P(z)=1/(4|z|)$ for negative $z$. Consider

$$I=1/(X+d)+P(z)+1/(Z+Y-X).$$

For each fixed interior point the rank restrictions and cubic envelopes hold
eventually. The signed integers $a_i+a_j-a_k$ over all distinct indices with
$i<j$ are globally distinct: move the subtracted terms across and use B3;
the subtracted indices must coincide. None is zero since zero belongs to the
translated set and pair sums are unique. The three terms use precisely the
three choices of subtracted index per sorted triple. Substituting $u=tx,v=ty$
turns $dx\,dy\,dt/t$ into $du\,dv\,dt/t^3$, cancelling the numerator $t^3$.
Each unit rank box has volume at most one, with absolute integer outputs
$O_m(R^3)$. Summing the two harmonic series gives

$$\limsup_R \mathbb E_R\iint I\,dx\,dy\le 15/(4m^3).$$

Expectations are logarithmic along the chosen subsequence. We lower-bound
the left side by Fatou, taking a liminf. At fixed interior points discarding
any bounded initial time interval costs vanishing probability; for reciprocals
use Jensen on the remaining normalized measure. Thus the last term contributes
at least $a^{-1}\int_0^1 y/(1+3y^3/4)\,dy$, by averaging $x^3$ over $[0,y]$
after Jensen in time.

## 2. Away from the diagonal: $y<23/25$

The first term contributes pointwise at least $1/[a(1-y^3+x^3)]$ in limiting
mean. Write $s=x^3+y^3$, $e=1-Z$, $f=s-X-Y$. Eventually $0\le e\le1$,
$0\le f\le s$, and $z=s-1+e-f$. Their limiting means for $e,f,z$ are
$1-a,s(1-a),a(s-1)$ respectively. For any $q>0$, the reciprocal tangents
give $P(z)\ge q+q^2 z$ on the negative side and $P(z)\ge2q-q^2 z$ on the
positive side.

* If $s\le1$, use the negative tangent minus $e(2q^2s-q)_+$ on both sides.
  Indeed $z\le se$ and $e\le1$, so the correction covers $2q^2z-q$ when positive.
* If $s>1$, use the positive tangent minus
  $(f/s)\max(qs/(s-1),q+2q^2)$. On a sign change $s-1\le f\le s$;
  the required correction is at most $q+2q^2(f-s+1)$. Check the two endpoints
  of this affine expression against the proposed correction.

Use a grid of $N=500$ per axis, keeping cells $0\le i<j<23N/25$ only.
Let $C_i=((i+1)^4-i^4)/(4N^3)$ be the cell mean of $x^3$, and let $L,U,H$
be the minimum, mean and maximum of $s$ on the cell. Jensen gives the first
term at least $1/[a(1-C_j+C_i)]$ on average. The second gives the following
cell means as lower bounds, also allowing zero:

* $H\le1$: $q+q^2a(U-1)-(1-a)(2q^2H-q)_+$;
* $L>1$: $2q-q^2a(U-1)-(1-a)\max(qL/(L-1),q+2q^2)$;
* otherwise use zero.

## 3. Near the diagonal: $23/25\le y<1$

Put $c=9/8$. For $X<d$, Cauchy gives $1/(X+d)+P(X-d)\ge c/d$.
For $X>d$ the sum is $2X/(X^2-d^2)$, decreasing in $X\le x^3$.
Consequently a lower bound is $d^{-1}g(x/d^{1/3})$, where $g(v)=c$ up to
$v=1$ and $g(v)=\min(c,2v^3/(v^6-1))$ thereafter. Write $F(v)=\int_0^v g$.
Integrating the kernel in $x$ gives $H_y(d)=d^{-2/3}F(y/d^{1/3})$. This
is convex: with $v=y/d^{1/3}$ the second derivative has sign given by
$10F+8vg+v^2g'$. On the nonconstant branch $v\ge13/10$ and
$-vg'/g=3(v^6+1)/(v^6-1)<5$; the first derivative is continuous at the join.

For fixed $y<1$, integrate only where the ranks and envelopes hold: the
omitted length is $O(1/t)$, so the integral is at least $H_y(d)-O(1/(td))$.
Here $d$ is eventually bounded below by a positive constant: there are
$\sim(1-y)t$ elements in the interval from $a_{\lfloor ty\rfloor}$ to
$a_{\lfloor t\rfloor}$, and their distinct triple sums fit in an interval
of three times its length. Jensen in time and Fatou in $y$ give
$\int_{23/25}^1 H_y(a(1-y^3))\,dy$ as a lower bound.

Here $v\ge b=13/10$. Up to $b$ use $g=c$, and thereafter use
$g(w)\ge2w^{-3}+2w^{-9}$ (both branches dominate it). Thus

$$H_y(d)\ge K d^{-2/3}-y^{-2}-d^2/(4y^8),\quad K=cb+b^{-2}+b^{-8}/4\ge1.019\cdot3(3/16)^{2/3}.$$

With $h=2/25$, $t=1-y$, use $(1-t+t^2/3)^{-2/3}\ge1+2(t-t^2/3)/3$.
Integrating and bounding the last error by $3h^3/[4(1-h)^8]\le1/1250$ gives

$$9(1.019)(3/(16a))^{2/3}h^{1/3}(1+h/6-2h^2/63)-2/23-1/1250.$$

## 4. Integer certificate

Run `node experiments/rank.cjs` (no dependencies). For $p=0.960,0.970$ choose
one signed line per cell by its value at $p$ among three candidate slopes
(discard nonpositive candidates) and the zero line. Optimality is unnecessary.
Replace $1/a$ by $(2p-a)/p^2$ and $a^{-2/3}$ by $p^{-2/3}(5p-2a)/(3p)$.
These tangents are positive throughout $[0,1]$. For the last term of section 1
use each interval's left numerator and right denominator. The resulting two
affine lower bounds need checking only at the endpoints of $[0,.965]$ and
$[.965,1]$, respectively.

The code uses $D=4N^3$ for cubic numerators, $Q=10^6$ for slopes and $S=10^{15}$
for totals. `A,B` encode $1000p,1000a$. `loss` rounds up in units of $1/(Q^2D)$;
`line` has denominator $1000Q^2D$. Positive contributions round down and the
single signed division loses an extra unit to allow truncation toward zero.
The cube root `T` rounds down by integer bisection. The four endpoint values
divided by $S$ all exceed $2.582$, hence exceed $15/[4(1.133)^3]$.
This uniform strict margin persists as $m$ tends to the liminf, as required.
