# Mixed moments of disjoint B3 blocks

Working argument for Erdos 41. Not a resolution or claim of novelty.
This tests two exponential sums at the same uniform frequency on the full circle.

Let S and T be nonempty disjoint subsets of a B3 set in [1,N], of sizes s,t.
For theta uniform modulo one let X,Y be the squared moduli of the corresponding
sums of exp(2 pi i a theta), divided by s,t respectively. Then

    E X = E Y = E XY = 1,    E Y^2 = E XY^2 = 2 - 1/t,    E Y^3 <= 6.

Indeed integrate term by term. For the mixed sixth moment a sum of one S term
and two T terms can agree only by matching the S term and permuting the T
terms. There are s(2t^2-t) choices. The other identities follow by the same
count, padding shorter equalities with identical terms. Likewise E X^3 <= 6.

## A defect surviving in every weak limit

Take a sequence with N tending to infinity and s,t >= c N^(1/3) for fixed
c > 0. Joint laws are tight by the first moments. Write U,V for any joint
weak limit along a subsequence. Uniform integrability through degree two
follows from the third moment bounds, using (X+Y)^3 <= 4(X^3+Y^3). Hence

    E U = E V = E UV = 1,     E U^2 = E V^2 = 2.

Nevertheless

    E UV^2 <= 2 - 9 c^3/64,     E U^2 V <= 2 - 9 c^3/64.

In fact on the arc |theta| <= 1/(6N) all phases, after a common rotation,
have real part at least sqrt(3)/2. Thus XY^2 >= 27 s t^2 /64 there. For any
fixed M>0, subtract the contribution of this arc from E XY^2 and add back at
most M/(3N) to bound E min(XY^2,M). Take the weak limit, then M to infinity
by monotone convergence. Swap S,T for the other bound. The variables in the
limit are uncorrelated but cannot be independent: large rare peaks disappear
from the mixed sixth moment, not from the lower ones.

## Application and remaining gap

If A(x) >= delta x^(1/3) eventually, choose integer K>1 with
(18/K)^(1/3) <= delta/2. Counting distinct sums gives A(x) <= (18x)^(1/3).
Take consecutive blocks (N/K^2,N/K] and (N/K,N] with N divisible by K^2.
Both meet the hypothesis with c = delta/(2 K^(1/3)). Thus an independent
limiting pair on even one subsequence would contradict positive lower density.
Disjoint frequencies alone do not give this independence.

The corresponding moment requirements for a pair are compatible for small c.
On (0,1,3) in each coordinate take the following joint masses divided by 900:

    136 105 59
    105 279 66
     59  66 25

Both marginal means are 1, second moments 2, third moments 5. E UV is 1
and both mixed cubic moments are 1.94. This is only a probability model,
not an integer B3 set.
