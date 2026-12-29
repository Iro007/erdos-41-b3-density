# Critical fractional growth and the integer obstruction in Erdős #41

Ignacio Rosales · 27–28 December 2026 · Partial result · Lean 4

For a set $A$ of natural numbers let $A(N)=|A\cap[1,N]|$. A $B_3$ set has
unique three-term sums up to permutation, including repeated entries.
[Erdős #41](https://www.erdosproblems.com/41) asks whether every infinite
$B_3$ set satisfies $\liminf_{N\to\infty} A(N)/N^{1/3}=0$.
**The question remains open.** We give a construction showing what is lost
when indicators in the representation constraints are allowed real values.

## Statements

For $t\in\mathbb Z$ use the following two families of triples in $\mathbb N^3$.

$$
\begin{aligned}
F_+(t)&=\{(x,y,z):x\le y\le z,\ x+y+z=t\},\\
F_-(t)&=\{(x,y,z):x\le y,\ z\notin\{x,y\},\ x+y-z=t\}.
\end{aligned}
$$

For $w:\mathbb N\to[0,1]$, the cost of a triple is the product of $w(i)$
over its **distinct** entries. Write $W(N)=\sum_{x=0}^N w(x)$.
Require that the sum of costs in each fiber be at most one. For infinite
fibers this means the bound holds on every finite subfamily.

1. For every set $A$, the indicator satisfies these constraints exactly
   when $A$ is $B_3$. This is [Erdos41.capacity_iff](Erdos41/Capacity.lean).
2. There is a single real weight satisfying all these constraints with
   $w(0)=0$ and, for **every** $N\ge 2^{24}$,

$$2^{-40} N^{1/3}\le W(N)\le 2 N^{1/3}.$$

The theorem [Erdos41.relaxed](Erdos41/Relaxation.lean) uses the equivalent
cubed inequalities. Thus extending the variables to the unit interval
allows critical lower growth. This concerns a nonlinear system. Its
feasible region need not be convex.

3. The **same** weight in statement 2 can be chosen so every $B_3$
   subset of its positive support satisfies, with one absolute constant,

$$A(N)\le 4(2^{21})^{1024} N^{127/384}\qquad(N\ge1).$$

Every $B_3$ subset of this support therefore loses a power of $N$
relative to its fractional mass, since $1/3=128/384$. A power saving
at every large cutoff is false for general infinite $B_3$ sets.
[Wang and Yang, Theorem 1.1](https://arxiv.org/abs/2611.01871)
give an example with $\limsup A(N)/N^{1/3}=1/3$ and zero lower limit.
Erdős #41 asks whether the lower limit always vanishes.

Separately, [Erdos41.finite_iff](Erdos41/Finite.lean) proves that the
original conjecture is equivalent to the following assertion.

> For every integer $k\ge1$ there is a finite $B$ such that every $B_3$
> subset $S$ of $[1,B]$ violates $N\le [k(S(N)+1)]^3$ for some $N\le B$.

This quantifies over a common horizon for each $k$. We have yet to prove
the assertion for all $k$.

### Pair windows

Write $W_h(x)=|A\cap[x,x+h)|$. The following statements were added on
28 December 2026 in [Windows](Erdos41/Windows.lean).

4. **Pair-window budget.** For every $B_3$ set $A$ and every $h\ge1$,

$$\sum_{a\le b,\ a,b\in A,\ a>0} W_h(a+b)\le h.$$

   This is [Erdos41.pair_window](Erdos41/Windows.lean), stated for every
   finite family of pairs. Equality occurs, for instance $A=\{1,2\}$, $h=1$.

5. **Harmonic budget.** Let $B\subseteq A\cap[1,\infty)$ be finite with
   $A(b)\ge cb^{1/3}$ for $b\in B$, and suppose
   $W_h(a+b)\ge\eta h(a+b)^{-2/3}$ whenever $b\in B$, $a\in A$ and
   $0<a\le b$. Then

$$\eta c^2\sum_{b\in B}\frac1{A(b)}\le\frac85.$$

   Suppose next $A(X_0)>0$, $A$ at least doubles along
   $X_0\le X_1\le\dots\le X_k$, the growth bound holds on $(X_0,X_k]$
   and the window bound holds at every $x\in(X_0,2X_k]$. Then
   $\eta c^2k\le16/5$. These are
   Erdos41.harmonic_budget and Erdos41.doubling_budget, with the
   hypotheses in cubed form.

6. **No uniformly regular profile.** There is no $B_3$ set $A$ with a
   constant $\eta>0$ such that for every $\kappa>0$ all large $x$ satisfy
   $W_h(x)\ge\eta hx^{-2/3}$ whenever $\kappa x\le h\le x$. This is
   Erdos41.no_uniform_regularity.

7. **Regular variation.** If $A$ is $B_3$ and
   $A(\lfloor\lambda N\rfloor)/A(N)\to\lambda^{1/3}$ for each
   $1\le\lambda\le3$, then $\liminf_{N\to\infty}A(N)/N^{1/3}=0$ in the
   real-valued form of the formal reference
   (Erdos41.regularly_varying). This covers $A(N)\sim cN^{1/3}$, excluded
   by [Helm (1996)](https://www.sciencedirect.com/science/article/pii/S0022314X96900694),
   and every $A(N)=N^{1/3}L(N)$ with $L$ slowly varying, for example
   $L(N)=2+\sin\sqrt{\log N}$. For an index $\rho\ne1/3$ the conclusion is
   elementary, since $\rho>1/3$ contradicts $A(N)^3\le81N$; only the
   index $1/3$ is formalized.

Statement 6 says that a counterexample must be macroscopically singular.
Its proof is quantitative: if $A(x)\ge cx^{1/3}$ for $x\ge X$, then for
every $\eta>0$ and every $h\ge X$ some $x\in(h,2M^kh]$ has
$W_h(x)<\eta hx^{-2/3}$, where $M=\lceil648/c^3\rceil+1$ and
$k=\lfloor16/(5\eta c^2)\rfloor+1$. So depleted windows of relative length
at least $1/(2M^k)$ occur near every scale. The arguments use only the
injectivity of $(a,b,c)\mapsto c-a-b$ and the cubic upper bound. Both
also hold for the feasible weights of statement 2, whose mass lies on
separated shells. These statements locate where a counterexample must
live. They do not cross the integrality barrier of statement 3.

## Proof of the capacity statements

### Indicators

In the positive fiber there is exactly one ordering for each multiset.
In a mixed collision $x+y-z=u+v-r$, uniqueness gives equality of
$\{x,y,r\}$ and $\{u,v,z\}$ as multisets. The restriction on $z$
forces $z=r$. Cancelling it and using the ordering gives the claim.
Conversely two unequal multisets of equal sum would cost two in a
single positive fiber. This also explains why we remove cancellations
such as $x+y-y=x$ in the mixed fiber.

### A tree for each shell

Put $Q=2^{24},\ R=Q/8,\ P=256$, so $Q=P^3$. For each $n\ge0$ start
from the integer prefix 2. For each parent $p$ choose one residue $z_p$
modulo eight and retain all its children

$$Qp+8j+z_p,\qquad 0\le j<R.$$

After $n$ rounds there are $R^n$ points in $[2Q^n,3Q^n)$.
Two distinct final points have distance outside every band
$[Q^k,7Q^k]$ for $0\le k\le n$. Indeed children of a single parent
are separated by at least eight, and one more digit changes a scaled
difference by less than $Q$. Equivalently, at the first divergence,
with $k$ digits left, the distance is strictly between $7Q^k$ and
$Q^{k+1}$. See [Layer](Erdos41/Layer.lean).

Give each final point mass $P^n/R^n$. Denote the layer by $f_n$ and
their sum by $v$. The shells are disjoint, $0\le v\le1$, $v(2)=1$
and $v(0)=0$. For $Q^p\le N<Q^{p+1}$ with $p\ge1$, the entire shell
$p-1$ contributes, and the total contribution through shell $p$ is at
most $2P^p$. Consequently

$$N\le Q^2\Big(\sum_{x\le N}v(x)\Big)^3,\qquad
\Big(\sum_{x\le N}v(x)\Big)^3\le 8N.$$

### Selecting the residues

For a finitely supported real sequence $g$ write $\tilde g(x)=g(-x)$,
$M(g)=\sum_x g(x)^2$ and $E(g)=M(g*\tilde g)$, with convolution on the
integers. Cauchy–Schwarz gives $M(g*h)^2\le E(g)E(h)$.
At depth $s$ distribute $P^n/R^s$ per prefix uniformly over its
$Q^{n-s}$ completions. Let $g_{n,0}$ be the initial profile and
$g_{n,s}$ for $s>0$ the successive profile changes, so
$f_n=\sum_{s=0}^n g_{n,s}$. We choose the residues so that, with $C=2^{32}$,

$$M(g_{n,s})\le C\,8^s/256^n,\qquad
 E(g_{n,s})\le C\,256^n/2^{18s}.$$

The first bound follows from total absolute mass at most $2P^n$
and maximum absolute coefficient at most $2\cdot8^s/P^{2n}$.
The initial profile also satisfies the energy estimate by the
bound $E(g)\le\|g\|_1^3\|g\|_\infty$.

For $s\ge1$ write $W=P^n/R^{s-1}$ and $L=Q^{n-s}$. The possible
changes $u$ at one parent have mean zero by the partition into
eight residue classes. Each has energy at most

$$B=(2W)^3(W/(RL)+W/(QL))=72W^4/(QL).$$

Given the sum $g$ of the changes at previous parents, write
$L_g(u)=2\langle g*\tilde g,g*\tilde u+u*\tilde g\rangle$.
Expanding the autocorrelation gives

$$E(g+u)=E(g)+L_g(u)+2M(g*u)
+ M(g*\tilde u+u*\tilde g+u*\tilde u).$$

The last summand is at most $6M(g*u)+3E(u)$ by Cauchy–Schwarz
and reflection. For the energy estimate alone, the mean-zero
condition lets us take $L_g(u)\le0$. Thus

$$E(g+u)\le E(g)+8M(g*u)+3E(u).$$

Induction gives $E(g)\le16j^2 B$ after $j$ parents, since
$M(g*u)\le4jB$ for the next increment. At $j=R^{s-1}$ this is at
most $C\,256^n/2^{18s}$. Every choice at an earlier depth may be
refined. See [Choice](Erdos41/Choice.lean), [Digits](Erdos41/Digits.lean)
and [Levels](Erdos41/Levels.lean).

### A uniform estimate for all signs and scales

Reflection preserves $M,E$. Applying Cauchy–Schwarz twice gives
$|(g*h*l)(t)|^4\le M(g)^2 E(h)E(l)$. Multiply this by the bound
with $g,h$ interchanged. For changes at depths $s,u,v'$ of layers
$n,m,k$ respectively, taking eighth roots bounds each coefficient by

$$C\,2^{-n-m+2k}\,2^{-s-u-v'}.$$

Summing the geometric series in the depths gives $8C\,2^{-n-m+2k}$.
Order the indices $n\ge m\ge k$. A nonzero coefficient at $t$ forces
$Q^k\le |t|\le9Q^n$. When the largest layer is unique it dominates.
When two largest layers coincide and their signs are opposite, the
gap around $[Q^k,7Q^k]$ prevents cancellation against the smallest
layer. This uses the gap even for very distant layers.

Let $p$ be the least nonnegative integer with $|t|\le9Q^p$.
Then $k\le p\le n$. Since $|n-p|+|m-p|+|k-p|\le2(n-k)$ and
$2^{-n-m+2k}\le2^{-(n-k)}$, the bound is at most
$8C\prod_{j\in(n,m,k)}(3/4)^{|j-p|}$, taking three factors
with multiplicity. The bound is symmetric and each geometric sum
is at most eight. All truncated, ordered signed triple convolutions
of $v$ are therefore at most $4096C=2^{44}$ by nonnegativity.
See [Interpolation](Erdos41/Interpolation.lean),
[Location](Erdos41/Location.lean), [Summation](Erdos41/Summation.lean)
and [Fractional](Erdos41/Fractional.lean).

### Counting repeated entries once

Set $w=\lambda v$ with $\lambda=2^{-24}$. The unrestricted bound
for the triples $(2,x,x)$ with signs $+,+,-$ gives
$\sum_x v(x)^2\le2^{44}$. In each class with exactly two distinct
entries ($x=y$ or $y=z$), each free coordinate determines the other.
By Cauchy–Schwarz the class costs at most $\lambda^2 2^{44}$.
There is at most one fully diagonal triple. The triples with all
entries distinct cost at most $\lambda^3 2^{44}$. The total is at most

$$\lambda+2\lambda^2 2^{44}+\lambda^3 2^{44}
=2^{-24}+2^{-3}+2^{-28}<1.$$

Rescaling the mass estimates gives the stated growth bounds.

## A single support with a power saving

We choose the residues in the preceding argument with a second objective.
This construction proves [Erdos41.support_gap](Erdos41/Support.lean).

### Counting candidate sets in an interval

Let $X,m,r,D$ be positive integers with

$$2r\le m,\quad 24X\le Dr^3,\quad XD^r\le Dr(D+1)^r.$$

The number of $m$-element $B_3$ subsets of $[0,X)$ is at most

$$4^r D^m (X+1)^{3r}.$$

We use the encoding method of
[Dellamonica et al., On the Number of $B_h$-Sets (2016)](https://doi.org/10.1017/S0963548315000206).
Their Theorem 2.2 gives a stronger count in the range we use below.
Their Proposition 4.6 gives the multiplicity bound $2r$ with $h=3$
and $s=2r$. We include proofs with explicit parameters for Lean.
[Authors' text](https://www.math.tau.ac.il/~samotij/papers/B_h-sets-revised.pdf)
Choose two disjoint $r$-element subsets $T,U$ of a candidate.
There are at most $(X+1)^{2r}$ choices for these two sets. Fix them.
For $v\in[0,X)$ write $B_v=v+T+U$. Each $B_v$ has size $r^2$.
For distinct $v,w$ among the remaining elements of the candidate,
$B_v$ and $B_w$ are disjoint by uniqueness of triple sums.

For any two distinct $v,w$ we have $|B_v\cap B_w|\le 2r$.
Write an overlap as $v+x+y=w+z+u$, with $x,z\in T$ and $y,u\in U$.
If $y=u$, the nonzero difference $z-x$ determines the ordered pair,
so there are at most $r$ choices. If $y\ne u$, fixing $x$ fixes the
triple $(z,u,y)$ since $z+u-y$ is fixed. Indeed two such representations
give $z+u+y'=z'+u'+y$, so $z=z'$ by disjointness and the nonzero
difference $u-y$ fixes the other two entries. See [Seeds](Erdos41/Seeds.lean).

For a pool $V\subseteq [0,X)$ of size $v_0>Dr$ let $d(v)$ count the
$w\in V$ for which $B_w$ meets $B_v$, including $v$. Counting incidence
pairs in $[0,3X)$ and using Cauchy–Schwarz gives

$$v_0^2r^4\le 3X\sum_{v,w\in V}|B_v\cap B_w|
\le 3X\left(v_0 r^2+2r\sum_{v\in V}d(v)\right).$$

Since $v_0r^2\ge6X$ we get $D\sum_v d(v)\ge 2v_0^2$.
At least $v_0/D$ vertices therefore have $d(v)\ge v_0/D$.
Record one such vertex belonging to the remaining candidate and delete
its entire neighborhood, keeping the vertex in the record. If none
belongs, record a special symbol and delete all high-degree vertices.
Each step leaves at most $D/(D+1)$ of the pool and uses at most $X+1$
symbols. After at most $r$ steps the pool has size at most $Dr$.
For each record the remaining choices number at most $4^rD^m$ by
summing $D^{-|S|}$ over all subsets $S$ of this pool and using
$(1+1/D)^D\le4$. The record and the remaining set recover the candidate.
See [Neighbors](Erdos41/Neighbors.lean) and [Counting](Erdos41/Counting.lean).

### Simultaneous selection of residues

At a refinement let $F$ be a family of candidate sets of leaves.
For each candidate and each parent it occupies, choose one required
residue using the smallest element there. Multiply the candidate's
score by eight for a match and zero for a mismatch. An unoccupied
parent multiplies by one. Every candidate starts with score one.
The sum $H$ of scores has zero mean change at each step, even when
other points of the candidate impose incompatible requirements.

Let $J=R^{s-1}$ be the number of parents at refinement $s$.
For nonempty $F$ take $c=32J^2B/|F|$, with $B$ the local energy bound
above. For empty $F$ use the original selection. At each parent choose the residue
so $L_g(u)+c\Delta H\le0$, possible by averaging. We claim that
after $j\le J$ parents,

$$E(g)+cH\le32J^2B+99JBj.$$

It holds initially. It implies $E(g)\le144J^2B$ and hence
$M(g*u)\le12JB$. The expansion above now bounds the increase of
the left side by $8\cdot12JB+3B\le99JB$. The energy bound still
fits since $144\cdot72\cdot2^{18}=(81/128)2^{32}$. For nonempty
$F$ the final score satisfies $H\le (131/32)|F|\le8|F|$. See
[Penalty](Erdos41/Penalty.lean) and [Levels](Erdos41/Levels.lean).

### Applying the two bounds

For $n\ge1024$ let $a=\lfloor n/16\rfloor$ and $b=\lfloor n/4\rfloor$.
Take $X=3Q^n$, $r=2^{8n-a-10}$, $m=1024r$ and $D=2^{3a+37}$.
The counting hypotheses hold since $X+1\le2^{24n+2}$,
$24X\le Dr^3$, $(24n+2)D\le r$, and $(1+1/D)^D\ge2$.
The candidate count is strictly below $(2^{1533r})^b$ because

$$2+1024(3a+37)+3(24n+2)<1533 b.$$

In each of the last $b$ refinements take all remaining candidates
compatible with the parent prefixes. If $\ell$ digits remain, the
number of occupied parents is at least $m-Q^\ell$. Each element
other than the minimum of its prefix yields a positive difference
less than $Q^\ell$, and these differences are distinct. Since
$Q^\ell\le r$, every survivor receives a score at least
$8^{512r}\ge 8\cdot 2^{1533r}$. Hence each refinement cuts the
candidate count by a factor of at least $2^{1533r}$. At depth $n$
the remaining count is an integer strictly below one. Any larger
$B_3$ subset would contain an $m$-element candidate.
See [Parameters](Erdos41/Parameters.lean),
[Survival](Erdos41/Survival.lean) and [Layer](Erdos41/Layer.lean).

Finally $e_n=2^{8n-\lfloor n/16\rfloor}$ at least doubles each step.
A $B_3$ subset of any shell has size at most $R^{1024}e_n$, using the
trivial size bound on the initial shells. For $Q^p\le N<Q^{p+1}$ its
total through $N$ is at most $2R^{1024}e_p$. Since
$e_p^{384}\le2^{384}(Q^p)^{127}$, this gives the uniform bound
$A(N)^{384}\le(4R^{1024})^{384}N^{127}$.


## Proof of the pair-window statements

**Statement 4.** Send a triple $(a,b,c)$ with $0<a\le b$, $c\in A$ and
$a+b\le c<a+b+h$ to $t=c-a-b\in[0,h)$. If two triples give the same $t$,
then $a+b+c'=a'+b'+c$, so the multisets $\{a,b,c'\}$ and $\{a',b',c\}$
agree. Since $c\ge a+b>b\ge a$, $c$ is neither $a$ nor $b$, hence $c=c'$.
Cancelling gives $\{a,b\}=\{a',b'\}$ and the order fixes the pair. The map
is injective into a set of $h$ values.

**Statement 5.** Fix $b\in B$ and $r=A(b)$, so $c^3b\le r^3$. Each of the
$r$ elements $a\in A\cap[1,b]$ has $a+b\le2b$. Its window therefore holds
at least $\eta h(2b)^{-2/3}\ge\frac58\eta hc^2/r^2$ elements, using
$4^{1/3}<8/5$. Summing over $a$ and $b$ and applying statement 4 to these
pairs gives $\frac58\eta hc^2\sum_b1/A(b)\le h$. Along a doubling chain the
elements of $(X_i,X_{i+1}]$ number at least $A(X_{i+1})/2$ and satisfy
$A(b)\le A(X_{i+1})$. Each step thus contributes at least $1/2$.

**Statement 6.** Windows with $h=x$ give $A(N)^3\ge(\eta/2)^3N$ for large
$N$. Put $c=\eta/2$, $M=\lceil648/c^3\rceil+1$ and
$k=\lfloor16/(5\eta c^2)\rfloor+1$. Since $A(N)^3\le81N$, the count at least
doubles along $X_i=X_0M^i$. Windows of length $h=X_0$ at
$X_0<x\le2X_0M^k$ satisfy $h\ge x/(2M^k)$. The hypothesis with
$\kappa=1/(2M^k)$ applies for large $X_0$, and $\eta c^2k\le16/5$
contradicts the choice of $k$.

**Statement 7.** If the lower limit is positive, the zero criterion of the
finite equivalence gives $k$ with $N\le(2kA(N))^3$ for large $N$. Given
$\kappa>0$ put $\delta=\min(\kappa,1)/4$. On the grid $\lambda_j=1+j\delta\le3$
all ratios $A(\lfloor\lambda_jN\rfloor)/A(N)$ eventually exceed
$\lambda_j^{1/3}-\delta/8$. For $\kappa x\le h\le x$ take
$j=\lfloor h/(\delta(x-1))\rfloor$. Monotonicity and $(1+t)^{1/3}\ge1+t/5$ on
$[0,2]$ give $W_h(x)\ge\frac{19}{160}\cdot\frac{h}{x-1}\cdot A(x-1)$. This is
the hypothesis of statement 6 with $\eta=19/(320k)$.

## Proof of the finite equivalence

If finite witnesses exist for every $B$ at fixed $k$, choose one for
each $B$ and take its coordinatewise limit along an ultrafilter extending
the cofinite filter. Every finite list of coordinates agrees with the
limit on a common filter set. This transfers both multiset uniqueness
and each prefix inequality. The latter force the limit set to be
infinite. Conversely any infinite witness to the inequalities restricts
to a finite witness for every $B$.

For an individual $B_3$ set, counting ordered triples gives
$A(N)^3\le81N$ even with the coarse bound of 27 orderings per sum.
So the normalized counts are eventually bounded and nonnegative.
If their lower limit is zero, take a cutoff $N>(2k)^3$ with
$A(N)<N^{1/3}/(2k)$. This violates the prefix inequality.
If violations exist for every $k$, each such $N$ exceeds $k^3$
and has $A(N)/N^{1/3}<1/k$. This proves both directions with
the real-valued liminf of the [formal reference](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/41.lean).

## Reproduction

Use Elan and Python 3.10 or later. From the repository root run

~~~sh
lake exe cache get
lake --wfail build
lake env leanchecker --fresh Erdos41
python3 experiments/check.py
python3 experiments/windows.py
~~~

The build prints axiom dependencies. The proofs use propext,
Classical.choice and Quot.sound. The Python scripts recheck finite
examples with exact arithmetic. The second one tests statement 4 on all
3,326 $B_3$ subsets of $[1,22]$ and a dense witness, both reaching
equality, and a non-$B_3$ control. See [the research record](RESEARCH.md)
for the experiments, sources, limits and remaining step.

This work was developed with Devin under Ignacio Rosales's direction
and checked by an independent Devin session. The statements
Erdos41.fractional, Erdos41.capacity_iff, Erdos41.relaxed, Erdos41.support_gap,
Erdos41.finite_iff, Erdos41.pair_window, Erdos41.harmonic_budget,
Erdos41.doubling_budget, Erdos41.no_uniform_regularity and
Erdos41.regularly_varying are formalized in Lean. The nonconvexity example
is checked with exact rational arithmetic in Python.
The multiset definition follows the Formal Conjectures
authors' Erdős 41 file, distributed under Apache 2.0.
