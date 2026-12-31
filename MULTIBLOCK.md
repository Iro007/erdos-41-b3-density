# Simultaneous block moments do not suffice for Erdos 41

Working note, not a B3 construction. This extends SPECTRAL.md beyond a single
pair. The variables below are arbitrary random variables, not characters.

## Statement

Use blocks indexed by i >= 1, with s_i = 16^i elements. Write K = 4096 and
let N_i = C K^i for an integer C sufficiently large, fixed for all i.
Choose **any** sets B_i of size s_i in (N_{i-1},N_i]. There is a joint law
of complex Z_i and a uniform frequency theta in [-1/2,1/2] such that:

1. Whenever |theta| <= 1/(6 N_i), simultaneously for every such i,
   Z_i equals the actual sum of exp(2 pi i b theta) over B_i divided by sqrt(s_i).
2. For any finitely supported nonnegative integer vectors p,q with sums
   |p|=|q| <= 3, the expectation of the product of Z_i^p_i times the conjugate
   powers with exponents q_i is zero unless p=q. For p=q it is the product
   of m_{p_i}(s_i), where

       m_0=1, m_1=1, m_2=2-1/s, m_3=6-9/s+4/s^2.

These are exactly the balanced moment identities that disjoint blocks of a
B3 set would satisfy. Orthogonality forces equal multisets, and for triples
there are 6s(s-1)(s-2)+9s(s-1)+s matched ordered pairs. The sizes above
would give positive lower density at exponent 1/3 if the blocks really formed
a B3 set. Thus these moments plus the central arcs cannot by themselves give
a contradiction at every positive density.

## Reference laws

Use independent complex coordinates with laws mu_i: independent uniform angle
and squared radius on 0,1,3,6 with probabilities chosen to have moments m_0
through m_3. For x=1/s the probabilities at 1,3,6 respectively are

    (6+4x^2)/10, (2+2x-4x^2)/18, (1-5x+4x^2)/90.

The remaining mass goes to zero. Substitution verifies the moments and all
weights are uniformly positive on 0 <= x <= 1/16. Call the product law mu.

For each coordinate use the basis 1 and the centered monomials

    F_{pq}(z) = z^p conjugate(z)^q - E_mu_i[z^p conjugate(z)^q],
    1 <= p+q <= 6.

There are bounded dual functions H_{pq} with zero mean and integral of
F_{ab} H_{pq} equal to the Kronecker delta. Indeed, the monomials are linearly
independent on the support: separate angular frequencies, then use four nodes
for frequency zero and three nonzero nodes for every other frequency (after
removing a radial power the polynomial degree is at most two there). Invert
the Hermitian Gram matrix and use conjugated basis functions. The duals for
swapped indices are conjugates. By compactness including the limiting law,
their sup norms on the support have a common finite bound D >= 1.

## The central branch

On |theta| <= 1/4 (probability 1/2), use the prescribed values at all active
coordinates, those with |theta| <= 1/(6 N_i). Sample inactive coordinates
independently from mu, independently of theta.
For a product F of centered monomials at distinct sites of total degree at
most six and nonempty support, write h(F) for its conditional expectation
on this branch. Let l,r be the first and last sites, d=r-l and k_i the
positive degrees on the support. An inactive site gives zero after averaging.
All sites are active with conditional probability 2/(3 C K^r). On that event
each factor has modulus at most 2 times 4^(i k_i), since sqrt(s_i)=4^i and
the reference radius is at most sqrt(6). Consequently

    |h(F)| <= (64/C) 4^(-d),

using sum i k_i <= 6r-d. This bound also works for d=0.

## The compensating branch

On the complementary half choose d >= 0 with probability w_d=2^(-d-2)
(the remaining probability 1/2 is reserved below). Partition the integer
line into intervals of length 2d+1 with a uniform random offset, then restrict
to positive sites. A support of diameter d is in one interval with probability
b_d=(d+1)/(2d+1). Conditional on this partition sample different intervals
independently. In each interval use the product reference law multiplied by
the density

    1 - sum_F h(F) H(F)/(w_d b_d),

where F ranges over products of total degree four through six in that interval
with diameter exactly d, and H(F) is the product of their duals. Terms come
in conjugate pairs or are real. Each correction integrates to zero. There are
at most 6 [2(2d+1)]^6 products (encode each monomial as up to six labelled
factors). Hence the deviation from one is at most

    (3072 D^6/C) [2(2d+1)]^6 2^(-d).

The supremum over d is finite before division by C, so one C makes all the
densities nonnegative. No dependence of D on C is involved.

With the reserved probability 1/2 instead use the full product law with density

    1 - 2 sum_F h(F) H(F)

summed over all nonempty centered products of degree at most three. This is
uniformly absolutely convergent and nonnegative for sufficiently large C:
for maximum index r the earlier estimate improves to (64/C) 4^(-3r), and
there are at most 3(2r)^3 products there. Both choices preserve conjugation.

For any test product F of degree at most six, a crossing of two or more
intervals contributes zero because every nonempty piece would need degree
at least four. For a product contained in one interval duality selects only
its own correction (a missing site has mean zero). Thus for degree four to
six the mean on the compensating branch is exactly -h(F), after multiplying
by w_d b_d. For degrees one to three the reserved law gives the same answer
after multiplication by 1/2. Averaging the two branches annihilates all these
centered products. Expanding ordinary monomials now proves the statement.

What is missing is global character structure: away from the prescribed arcs
these random variables need not be the Fourier sums of any integer sets.
