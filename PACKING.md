# Quantitative spacing obstruction for Erdos 41

Working proof, not a solution or a claim of priority. Compare the
[stationary singularity theorem](https://github.com/dhhjejjd/erdos-b3-density/blob/main/stationary.md)
for qualitative context and [this finite gap bound](https://erdosproblemaday.com/submission/bu0cwq).
Here the spacing changes with the shell. The argument is finite and gives
an explicit (very large) uniform threshold. Repetitions in B3 sums are allowed.

## Statement

Fix $0<\beta,\gamma,\eta\le1$. Call $n\ge0$ good if, writing $X=2^n$,
there are at least $\beta X^{1/3}$ elements of a B3 set in $[X,2X)$ with
mutual distances at least $\gamma X^{2/3}$. In any interval of $T$ consecutive
nonnegative exponents with $T\ge 16K/\eta$, at most $\eta T$ are good.
The bound is uniform over all finite and infinite B3 sets.

Choose a positive integer $J$ with $(17/16)^J>2/(\beta\gamma)$. Starting at
$u_0=0$, for $j=0,\ldots,J-1$ use $u=u_j$ and put

$$R_j=\lceil 4J(u+3)/\eta\rceil,\qquad L_j=\lceil 96\cdot 2^{(u+3+R_j)/3}/(\beta^3\eta)\rceil,$$

$$u_{j+1}=u+R_j+5+L_j,\qquad K=u_J.$$

## Energy and shifts

Fix one separated witness per good exponent. For now consider only good
$n\ge3K$. Rescale its witness of size $M$ into $[0,1)$ by $b\mapsto b/X-1$.
Spread its uniform probability evenly in each half-open dyadic cell of depth
$k$, obtaining a step density $f_k$ extended by zero outside the interval.
Write $E_k=\|f_k\|_2^2$. Cell averaging gives $E_0=1$ and
$\|f_l-f_k\|_2^2=E_l-E_k$ for $l\ge k$. By spacing,

$$E_K\le\|f_K\|_\infty\le(2^K+X^{1/3}/\gamma)/M\le2/(\beta\gamma).$$

Thus for some $j$, $E_{u_{j+1}}\le17E_u/16$; assign the shell to one such $j$.
For $u\le l\le u_{j+1}$ and $0\le t\le2^{-u-2}$, translating $f_u$ by $t$
retains at least $3E_u/4$ in its inner product with itself, just from overlaps
of each cell with itself. Replacing the first copy by $f_l$ and then the second
costs at most $(1+\sqrt{17/16})E_u/4$ by Cauchy. The resulting overlap is at
least $1/5$.

## Old tags and the common output budget

Within the given interval of exponents seek a good $n'$ with
$n-u-3-R_j\le n'\le n-u-3$. For each fixed $j$, at most
$(u+3)(1+T/R_j)$ good exponents fail this search. Indeed, $n-u-3$ must lie
before the first good exponent or in a gap of more than $R_j$ steps between
successive good exponents. In either case $n$ is among the first $u+3$
integer positions starting at the next good exponent, and long gaps are disjoint.
Summed over assignments these losses are at most $K+\eta T/4$.

For each remaining shell choose one such $n'$ and take all its witness
elements $a$ as tags. They satisfy $2^{-u-3-R_j}X\le a<2^{-u-2}X$.
For each of the $L_j$ levels $u+R_j+5<l\le u_{j+1}$ set $h=X2^{-l}$ and
apply the overlap bound with $t=a/X$. Each ordered witness pair $(b,c)$
contributes at most $2^l/M^2$ to the inner product and contributes only if
$|c-b-a|<2h$, since each point moves within a cell of width $h$ in original
units. Thus for each tag there are at least $M^2 2^{-l}/5$ such pairs.
Here $a>2h$, so $a<b<c$. Multiplying by the tag count gives at least

$$\beta^3 2^{-(u+3+R_j)/3} h/5$$

triples. Divide by $h$ and sum over the levels: each retained shell contributes
at least $96/(5\eta)$.

For a fixed integer $n-l$ all outputs $c-b-a$ are distinct: B3 identifies
$c$ and then the ordered pair of smaller elements; $b$ identifies its shell
and the fixed exponent then determines $l$. There are fewer than $4h$
possible integers, so the normalized sum over all shells and levels is at
most $4(T+K)$. The count of good exponents is therefore at most

$$3K+K+\eta T/4+(5\eta/24)(T+K)\le\eta T.$$

## Implication and limit

For any fixed $\gamma>0$, the number of consecutive gaps starting in
$[X,2X)$ of length at least $\gamma X^{2/3}$ is $o(X^{1/3})$ in the
following sense: for each fixed positive tolerance the violating exponents
have upper Banach density zero. Indeed the left endpoints are separated;
reduce $\gamma$ to 1 if necessary.

If $A(x)\ge\delta x^{1/3}$ eventually, group a fixed number of adjacent shells
so that each group contains a positive constant times its top scale to the
one-third power in points (use $A(x)\le(18x)^{1/3}$ for the lower endpoint).
Thus at typical groups the proportion of gaps of natural size or larger tends
to zero. The estimate controls the count of those gaps, not their total length.
An exceptional minority can still carry nearly all the length. No contradiction
with positive lower density has been derived.
