# Critical fractional growth and the integer obstruction in Erdős #41

Ignacio Rosales · 27 December 2026 · Partial result · Lean 4

For a set $A$ of natural numbers let $A(N)=|A\cap[1,N]|$. A $B_3$ set has
unique three-term sums up to permutation, including repeated entries.
[Erdős #41](https://www.erdosproblems.com/41) asks whether every infinite
$B_3$ set satisfies $\liminf_{N\to\infty} A(N)/N^{1/3}=0$.
**The question remains open.** We give a construction showing what is lost
when indicators in the representation constraints are allowed real values.

## Two statements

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

Separately, [Erdos41.finite_iff](Erdos41/Finite.lean) proves that the
original conjecture is equivalent to the following assertion.

> For every integer $k\ge1$ there is a finite $B$ such that every $B_3$
> subset $S$ of $[1,B]$ violates $N\le [k(S(N)+1)]^3$ for some $N\le B$.

This quantifies over a common horizon for each $k$. We have yet to prove
the assertion for all $k$.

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

Given the sum $g$ of the changes at previous parents, choose the
next change $u$ so that the linear term of $E(g+u)$ is nonpositive.
Expanding the autocorrelation and bounding the square of a sum of
three terms by three times the sum of their squares yields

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
~~~

The build prints axiom dependencies. The proofs use propext,
Classical.choice and Quot.sound. The Python script rechecks finite
examples with exact arithmetic. See [the research record](RESEARCH.md)
for the experiments, sources, limits and remaining step.

This work was developed with Devin under Ignacio Rosales's direction
and checked by an independent Devin session. The mathematical claims
in this version are formalized in Lean except for the finite illustrative
experiments. The multiset definition follows the Formal Conjectures
authors' Erdős 41 file, distributed under Apache 2.0.
