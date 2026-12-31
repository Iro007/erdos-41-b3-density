# A critical integer Sidon set passing the hybrid sieve

Working proof. This is NOT a counterexample to Erdos 41. It addresses the
specific inequality in HYBRID.md, even with honest cardinalities at every
sufficiently large cutoff. In particular the upper-bound inequality loses
information compared with exact B3 identities.

## The random step

Select each integer n >= 5 independently with probability c n^(-2/3), where
0 < c < 1 is a sufficiently small fixed constant. Write M=N^(1/3). For each
integer h let R_h count ordered selected quadruples in [5,N] satisfying

    a+b-c'-d = h,    {a,b} disjoint from {c',d}.

Repetitions on the same side are allowed. Here c' is an integer variable.
Almost surely, eventually for all N and all h,

    R_h <= c M / 100.

Proof: split into the finitely many equality patterns. Each is a sum P of
indicator monomials on distinct sites, subject to a single linear equation
on k=2,3,4 variables with all coefficients nonzero and fixed. Uniformly in
the right side the mean is O(c^4 M + log(2N)). Indeed, in the range where
the maximum variable is in [D,2D), choose which variable is the maximum.
Its value is forced by the others, and its probability costs at most
c D^(-2/3). Each remaining variable costs O(c D^(1/3)) after summing.
Sum over dyadic D. With any nonempty subset of the variables fixed and
their probability factors omitted, the same argument on the free variables
gives O(log(2N)), including the fully fixed case.

For clarity, E(P-EP)^12 is O(M^6 log(2N)^12). Expand in centered monomials.
A tuple with an isolated support has zero expectation by independence.
Otherwise its intersection graph has at most six components. The absolute
expectation is bounded by 2^12 times the product of the site probabilities
over the union, by expanding the centerings. Order each component starting
with a root, each subsequent support meeting an earlier one. There are only
constantly many orders and overlap patterns. In summing the union weights
charge each site on first appearance: a root costs O(M) and each nonroot
O(log(2N)) by the fixed-variable estimate, uniformly in all preceding values.
These uniform bounds apply by summing backwards. This proves the estimate.

Markov at any fixed positive multiple of M, followed by a union bound over
|h| <= 2N and all patterns, costs O_c(N^(-1) log(2N)^12). This is summable
on powers of two. Choose c small enough that the total mean bound is below
c M / 400 eventually, and take total deviation threshold c M / 400. By
Borel-Cantelli the bound c M / 200 holds eventually on powers of two.
Monotonicity and 2^(1/3) < 2 give the stated bound at every cutoff.
The selected count is asymptotic to 3c M almost surely, for example by
Chernoff bounds and Borel-Cantelli over all N.

## Alteration

Delete the largest site of each quadruple counted by R_0. The surviving
set is Sidon: any nontrivial equality of pair sums has disjoint sides.
Deletion costs at most R_0 in each prefix, because the largest site lies in
that prefix only for a quadruple wholly inside it. Hence the remaining count
m is between 2c M and 4c M eventually. At zero the four-term count is now
2m^2-m; elsewhere it is at most 4m + c M / 100 <= 5m, since the cancelled
solutions use a unique ordered difference and one free term.

To force a violation, adjoin the Sidon seed {1,2,4} **before** deletion,
preserving it by the largest-site rule. It has 1+1+4=2+2+2. The extra
disjoint quadruples involving the seed cost o(M) uniformly in h almost surely:
after fixing the seed entries there are at most three free distinct sites,
so the mean is O(log(2N)) and the same centered moment proof applies (constant
terms contribute O(1)). Thus the bounds on m and the relaxed cap 5m still
hold. No nontrivial pair collision lies wholly inside the seed.

## Recovering exactly the inequality of HYBRID.md

There is slack in the doubling step of that proof. Use weighted Cauchy on
the coefficients of W with weights w_j=1-|j|/(2B) on the frequency side
and reciprocal weights on the coefficient side. Write D for the product
on the left in HYBRID.md. The squared coefficients have total mass at most
D. Under their normalized law, j is the sum of the independent offsets
j_i t_i: the modular coordinates contribute no offset, and frequencies are
distinct. For each Fejer factor the squared coefficients off zero are proportional to
(1-|j_i|/P_i)^2 and the central coefficient is at least as large as the
extrapolated central value. The resulting mean is at most

    P_i (P_i^2-1) / (2 (2 P_i^2+1)) <= (P_i-1)/2

by summing squares and cubes. Thus E|j| <= B/2 and the reciprocal-weighted
coefficient norm squared is at most 3D/2 since 1/w_j <= 1+|j|/B.
The frequency-side bound before doubling is now

    4 QB/m^2 + 5 QL/m^3.

Consequently D^2 <= (3D/2)(4 QB/m^2 + 5 QL/m^3), implying the original
inequality with both constants 8. This holds for all admissible parameters
simultaneously. The seed proves that passing all these tests is weaker than
being B3. The construction does not enforce the disjointness of new pair
differences from old four-term differences required in the original problem.
