# A hybrid sieve and its limitation for Erdos 41

Working argument, not a solution. Compare Hisatsuga, Miyazaki and Pohoata,
[Proposition 2.1](https://arxiv.org/abs/2611.03609), for the modular product.

Let A in [1,N] be B3 of size m>0. Choose pairwise coprime moduli q>1 of
product Q (possibly 1), and let k_q be the number of occupied classes.
Choose integers L,B >= 1 with QL>4N and 4B<L. Choose positive integer
frequencies t_i and orders P_i >= 2 such that all sums of j_i t_i with
|j_i|<P_i are distinct and in [-B,B]. Partition the unit circle into 2P_i
equal arcs; let n_i count those hit by t_i A/(QL). Define

    G_q = q/k_q,    G_i = max(1, 2P_i/(5 n_i)).

Then

    product_q (1+(G_q-1)^2/(q-1)) product_i (1+(G_i-1)^2/(P_i-1))
        <= 8 QB/m^2 + 8 QL/m^3.

## Upper estimate

Let F be the mean of exp(2 pi i a theta) over A. For the fourth power of
its modulus the coefficient at h is r(h)/m^4, where r counts ordered
representations h=a+b-c-d. At zero r=2m^2-m. At a nonzero difference of A
only cancellations are possible by B3, and the endpoints are unique, giving
4(m-2)+4=4m-4. Otherwise fix a: b-c-d determines b and the unordered pair
c,d by B3 since b cannot cancel. Thus r(h)<=2m in this last case.

Sum |F|^4 at theta=u/Q+j/(QL), u modulo Q and |j|<2B, with weights
1-|j|/(2B). Orthogonality gives Q times the sum of r(h)/m^4 times the
Fejer kernel of order 2B at h/(QL), restricted to Q dividing h. These
nonnegative kernel values sum to at most L since the relevant h/Q are
distinct modulo L. Indeed the full L-grid sum is L by the constant term.
The kernel at zero is 2B. Doubling the bound covers the unweighted sum
for |j|<=B, as claimed.

## Lower estimate

Use a product W on integer differences of factors 1-v+vK with
v=(G-1)/(p-1), where p=q or P_i. The modular K is q times the indicator
of divisibility by q. The other K is the Fejer kernel of order P_i at
t_i h/(QL), namely the squared modulus of the geometric sum with P_i
terms divided by P_i. On the same arc it is at least 4P_i/pi^2 by the
sine formula. Drop factors with G=1. For every subset of factors two
independent uniform elements of A agree in all its bins with probability
at least the reciprocal of the product of the occupied counts, by Cauchy.
Consequently expanding W gives E W(a-b) >= product (1-v+vG), the left
side of the asserted inequality.

By CRT and the frequency assumptions all product frequencies are distinct
and in the sampled grid. Each factor has squared coefficient norm at most
1+v^2(p-1) by the triangular Fejer coefficients (or exactly this for q).
Thus the squared norm of the product is at most the same left side.
Cauchy applied to the coefficients against |F|^2 proves the assertion.

## Why this does not close the problem

The argument works for probabilities from nonnegative weights of total mass
m whenever the weighted four-term counts satisfy the same upper bounds.
The witness of Erdos41.fractional in Erdos41/Fractional.lean has all signed
ordered triple costs at most 2^44, hence after multiplying the weights by
2^(-24) they are at most one. Fixing one entry now gives r(h)<=m even at
zero. For m>=1 this suffices. This single model has critical lower growth
at every large cutoff. Thus this family of inequalities alone, with mass in
place of cardinality, does not contradict positive lower growth. Its support
is not a B3 set.
