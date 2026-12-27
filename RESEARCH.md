# Erdős #41 — distinct triple sums

## Exact problem, 27 December 2026

For an infinite set $A\subseteq\mathbb N$, assume all sums of three
elements determine the three-element multiset. Repetitions are allowed.
Writing $A(N)=|A\cap\{1,\dots,N\}|$, must
$\liminf A(N)/N^{1/3}=0$? A disproof requires one positive lower
bound valid at **every** sufficiently large cutoff. The listed prize
is $500. The odd order three question is open.

- [Statement and prize](https://www.erdosproblems.com/41),
  [problem and attempts](https://erdosproblemaday.com/problem/41),
  [formal reference](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/41.lean),
  [teorth catalog](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml).
- [Helm (1996)](https://www.sciencedirect.com/science/article/pii/S0022314X96900694)
  excludes convergence to a positive constant.
  [Recent Lean work](https://github.com/patators-commits/erdos-41-1191-densities)
  treats regular growth and upper bounds on the liminf.
  [Beltran's finite interval bounds](https://erdosproblemaday.com/submission/lhuvef)
  leave arbitrarily small positive lower bounds possible.
- The [scaling limit notes](https://github.com/dhhjejjd/erdos-b3-density)
  exclude absolutely continuous components at typical scales and establish
  finite critical pair energy. A positive lower bound would require
  singular, irregular profiles. A different claimed solution was
  [withdrawn](https://github.com/doublegate/Erdos_41).
- [The parity obstacle](https://erdosproblemaday.com/day/41-b3-density).
  Taking close pairs of two-term sums would test a four-variable form.
  The hypothesis gives injectivity only on three-variable signed sums
  after cancellation of common terms.

## Status and references

The Lean files prove an exact finite reformulation and a critical-growth
relaxation. The full conjecture remains open. The code builds with
Lean 4.36.0 and Mathlib v4.36.0. The audit commands and detailed arguments
are in the README.

- [Voskresenskii](https://zenodo.org/records/25465347) discusses
  signed forms and obstructions to first-moment arguments.
  [Li, Lemma 1](https://arxiv.org/abs/1102.1836) and
  [Bravo, Ruiz and Trujillo, Theorem 3](https://revistas.unal.edu.co/index.php/recolma/article/view/31840)
  are antecedents for mixed-sum uniqueness. Priority for the precise
  weighted construction remains unverified.
- [Beltran](https://erdosproblemaday.com/submission/lhuvef)
  already used a compactness criterion with a specified start and a
  density threshold. We use the additive one inside the cube to absorb
  every initial segment. The proof of both directions is in Lean.
- [Hisatsuga, Miyazaki and Pohoata](https://arxiv.org/abs/2611.03609)
  exclude critical growth under residue deficiencies on sufficiently
  many primes. A general infinite set need not satisfy that hypothesis.
- [Dellamonica et al.](https://doi.org/10.1112/plms.12082)
  count finite sets with unique sums. Their counting method motivates
  a test of which supports admit extraction at the critical exponent.

## Failed routes and what was proved

1. Close pairs of two-term sums test four entries. The same nonzero
   difference can occur in several disjoint four-term configurations
   without violating uniqueness of triple sums. Counting one output per
   difference would silently assume a stronger condition.
2. In the attempted multiscale argument, a small tag $x$ should force many
   near coincidences $z-y\approx x$ across comparable large shells.
   The weighted construction uses a tree in each shell whose differences
   miss the bands $[Q^k,7Q^k]$. The shell increments have controlled
   fourth moments. This gives a single weight with critical growth
   and bounded convolution for all signs, targets and truncations
   (Erdos41.fractional).
3. For an infinite indicator, cancellation triples $(a,b,b)$ defeat the
   unrestricted signed bound. Moreover, the probability of selecting a
   repeated entry only pays for it once. The revised fibers omit
   cancellations, impose order and charge one factor per distinct entry.
   Their unit capacities on indicators are equivalent to the original
   multiset hypothesis (Erdos41.capacity_iff). A real-valued witness
   still exists at every cutoff (Erdos41.relaxed).
4. Independent sampling controls expected counts. The finite example
   with marginal $17/25$ at $1,2,3$ excludes even correlated sampling
   with those same marginals. The expectation of the size would exceed
   two. Conversely the uniform mixture of $\{1,2\}$ and $\{2,3\}$
   has marginal-vector cost $5/4$ at target six. These two tests were
   suggested in adversarial review. The two-point examples alone do
   not exclude loss of a constant factor on an infinite support.
5. Compactness yields Erdos41.finite_iff. A finite obstruction for
   finitely many choices of $k$ leaves the problem open for greater $k$.
   Taking a different witness for each cutoff with a fixed $k$, on the
   other hand, would suffice for a counterexample.

## Reproduction and review

The independent reviewer compiled the first construction, expanded the
signed sums, and detected a missing root module. The root module and the
manifest have been corrected. A second pass checked both capacities,
repetitions, constants and the unrestricted multiset quantifiers.
The default build also succeeded in a clean clone. The Lean declarations
report only propext, Classical.choice and Quot.sound.

The Python experiment checks every subset of $[0,12]$ and all smaller
prefixes. At the largest cutoff the counts by sizes zero through four
are $1,13,78,206,16$. It checks both rounding examples using rationals
and tests a two-level tree of base six with steps of three. There are
297 distinct nonempty subsets surviving in at least one toy tree.
These are finite checks.

## Next calculation

Bound the number of large $B_3$ subsets inside one random digit tree.
At fine levels each surviving subset must occupy many different
prefixes, since it has distinct positive differences. Compare the
resulting survival cost to a finite encoding using two disjoint seeds
and disjoint translates of their pair sumset. Test whether this can
be maintained simultaneously with the energy bound. Even if it can,
the original question still requires a restriction on *every* possible
indicator or an infinite construction outside that particular support.
