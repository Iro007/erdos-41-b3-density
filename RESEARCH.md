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

The Lean files prove an exact finite reformulation, a critical-growth
relaxation and a uniform power saving for all $B_3$ subsets of the positive
support of one feasible weight. The full conjecture remains open. The code builds with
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
- [Dellamonica et al., On the Number of $B_h$-Sets (2016)](https://doi.org/10.1017/S0963548315000206)
  count finite sets with unique sums. See Theorem 2.2 for the count
  and Proposition 4.6 for the multiplicity bound in the
  [authors' text](https://www.math.tau.ac.il/~samotij/papers/B_h-sets-revised.pdf).
  The two-seed encoding here uses explicit, deliberately coarse parameters.
- [Wang and Yang](https://arxiv.org/abs/2611.01871) construct infinite
  extensions with prescribed positive upper limit and zero lower limit.
  To separate consecutive blocks they give a gap between distinct
  two-term sums larger than three times the previous cutoff. For a new
  block of $m$ points in an interval of length $X$, its $m(m+1)/2$
  sums occupy length at most $2X$. At critical size the largest possible
  minimum gap is $O(X^{1/3})$, so that sufficient condition forces a
  jump in scale.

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
   with marginal $17/25$ at $1,2,3$ excludes any law supported on
   $B_3$ sets with those marginals. The expected count among them would exceed
   two. Conversely the uniform mixture of $\{1,2\}$ and $\{2,3\}$
   has marginal-vector cost $5/4$ at target six. These two tests were
   suggested in adversarial review. These examples on three integers alone do
   not exclude loss of a constant factor on an infinite support.
5. Compactness yields Erdos41.finite_iff. A finite obstruction for
   finitely many choices of $k$ leaves the problem open for greater $k$.
   Taking a different witness for each cutoff with a fixed $k$, on the
   other hand, would suffice for a counterexample.
6. The obstruction to selection can persist across *all* cutoffs.
   Erdos41.support_gap constructs one feasible real weight with
   $W(N)\ge2^{-40}N^{1/3}$ for $N\ge2^{24}$ on whose support every
   $B_3$ set has $A(N)=O(N^{127/384})$. The proof combines a count of
   finite candidates with a deterministic choice of residues to control
   both energy and the number of surviving sets. The final
   $\lfloor n/4\rfloor$ levels of shell $n$ eliminate them all above
   the threshold in the README. The approach grew out of the first
   reviewer's proposal to use a random tree. The exponent here comes
   from the explicit parameters checked in Lean. This construction
   rules out a selection theorem guaranteeing even a fixed positive
   fraction of the weighted mass for arbitrary such weights. It yields
   no bound of smaller order for sets outside the chosen support.

## Reproduction and review

The independent reviewer compiled the first construction, expanded the
signed sums, and detected a missing root module. The root module and the
manifest have been corrected. A second pass checked both capacities,
repetitions, constants and the unrestricted multiset quantifiers.
The default build also succeeded in a clean clone. The Lean declarations
report only propext, Classical.choice and Quot.sound.

A separate reviewer reproduced the expanded proof with the strict build,
fresh kernel replay and the finite experiments. A supplementary combined
replay without the fresh option exited with code 139 on that machine.
All 20 modules passed separately. The reviewer also checked that the
whole positive support violates the power saving at $N=Q^{n+1}$ for
$n\ge2048$ because shell $n$ alone contains $R^n$ points. We clarified
the $B_3$ hypothesis and corrected the discussion of the universal claim
using Wang and Yang. The novelty of the joint construction is unverified.

The Python experiment checks every subset of $[0,12]$ and all smaller
prefixes. At the largest cutoff the counts by sizes zero through four
are $1,13,78,206,16$. It checks both rounding examples using rationals
and tests a two-level tree of base six with steps of three. There are
297 distinct nonempty subsets surviving in at least one toy tree.
The script also tests 3,240 splits into two pairs and two remaining
points of six-element $B_3$ sets in $[0,50]$ containing zero. The maximum
overlap in the two-seed check is two. It checks the exponent inequalities
for $1024\le n\le100000$. These are finite checks. The separate Lean
proof treats arbitrary seed sizes and all $n\ge1024$.

## Next calculation

For two disjoint parts $S,T$ of an actual $B_3$ set, all the translates
$s+T+T$ for $s\in S$ are disjoint. Thus the four-term differences
of $T$ miss every nonzero difference of $S$. When $T$ has critical
size at $X$, closeness of its pair sums at scale $H$ forces many
four-term differences in $[-H,H]$ once $H$ is large compared to
$X^{1/3}$. Test whether the exceptional shifts left by *all* blocks
can contain the differences of an earlier critical set $S$. Bounding
just the number of represented shifts by a positive fraction of $H$
still allows all $O(H^{2/3})$ old differences to be missed.

## 28 December 2026: pair windows

Aim: continue toward the full conjecture. It remains open. The new
formal statements are 4 to 7 of the README, in
[Windows](Erdos41/Windows.lean).

1. Positive forms. A $B_3$ bound on $\sum K(a+b-c-d)$ or on a sixfold
   form keeps one free variable, so it grows with the top scale, while
   each lower scale contributes a decaying amount. Restricting the free
   variable to small elements leaves the diagonal $c=a$, which is of the
   same size. No logarithmic gain was found.
2. Holes. For a split $L\cup T$ at scale $X$ both $(T-T)\cap(2L-2L)$ and
   $(2T-2T)\cap(L-L)$ are $\{0\}$. A uniformly distributed finite $B_3$ set
   cut into two halves satisfies both with $|L|,|T|\asymp X^{1/3}$. Any
   contradiction must use that $L$ is critical at all smaller scales.
3. Near sums. The triples $0<a\le b$, $c\in A$, $0\le c-a-b<h$ number at
   most $h$ (statement 4). A scale at which $A$ is regular at resolution
   $h$ contributes about $h$, so only boundedly many such scales fit. The
   harmonic weighting $1/A(b)$ makes this exact (statements 5 and 6).
   Regular variation of index $1/3$ is excluded (statement 7). This
   extends the case $A(N)\sim cN^{1/3}$ of Helm (1996).
4. Constructions. Product digit sets fail even the Sidon property.
   Moment curves $\{(x,x^2,x^3)\}$ over $\mathbb F_{p^m}$ are critical but
   nest only along subfield towers, so they reach the critical exponent
   only at checkpoints, as in Wang and Yang. We did not settle the
   analogue in $\mathbb F_p[t]$, where nested moment curves meet the same
   obstruction.

Limits. Statements 4 to 7 use only the injectivity of
$(a,b,c)\mapsto c-a-b$ and $A(N)^3\le81N$. Both hold for feasible
weights, and the weight of statement 2 lives on separated shells. So a
counterexample must be macroscopically singular at every scale, with
depleted windows of relative length at least $1/(2M^k)$ near each scale
(README, statement 6). Excluding such profiles needs integrality,
which statement 3 supplies for one support only.

Checks. `python3 experiments/windows.py` verifies statement 4 for all
3,326 $B_3$ subsets of $[1,22]$ and every relevant $h$, with equality in
2,175 cases. It also checks Beltran's 18-element witness, which reaches
equality, and rejects the non-$B_3$ control $\{1,2,4\}$. The strict build
passes and the five new theorems use propext, Classical.choice and
Quot.sound only. `lake env leanchecker --fresh Erdos41.Windows` replayed
the new module and all its imports, Mathlib included, without errors.
