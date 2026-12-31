module

public import Erdos41.RankBound
public import Erdos41.RepeatedShift

/-!
# Statement-Fidelity Bridge & Non-Vacuity Witnesses (G2)

Checks definitional equality with `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/41.lean`, declaration `Erdos41.erdos_41`),
packages the exact partial theorem `erdos_41_partial_1129` (same binders and
expression as upstream `erdos_41`, replacing `= 0` by `< 1129 / 1000`), and
exhibits finite and infinite non-vacuity witnesses for the `B₃` hypotheses.
-/

@[expose] public section
namespace Erdos41

/-- Verbatim copy of `Erdos41.NtupleCondition` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/41.lean`). -/
def FC_NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

/-- Definitional equality between the local and upstream `NtupleCondition`. -/
theorem fc_ntuple_iff {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) :
    NtupleCondition A n ↔ FC_NtupleCondition A n := Iff.rfl

/-- Exact-signature partial result matching upstream `Erdos41.erdos_41`
(weakening `= 0` to the unconditional upper bound `< 1129 / 1000`). -/
theorem erdos_41_partial_1129 (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (_h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) < 1129 / 1000 :=
  liminf_lt_1129 h_triple

/-- Upstream-copy formulation using `FC_NtupleCondition`. -/
theorem fc_erdos_41_partial_1129 (A : Set ℕ) (h_triple : FC_NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) < 1129 / 1000 :=
  erdos_41_partial_1129 A h_triple h_infinite

/-- Finite non-vacuity witness: `{1, 2}` is a `B₃` set. -/
theorem b3_finite_nonvacuous : NtupleCondition ({1, 2} : Set ℕ) 3 := by
  intro I J hi hj ci cj he
  rw [Multiset.card_eq_three] at ci cj
  obtain ⟨x, y, z, rfl⟩ := ci
  obtain ⟨u, v, w, rfl⟩ := cj
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hi hj
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at he
  rcases hi with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
    rcases hj with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
    first | omega | rfl | (simp only [Multiset.insert_eq_cons]; decide)

/-- Infinite non-vacuity witness: the hypotheses of `Erdos41.erdos_41`
(`NtupleCondition A 3 ∧ A.Infinite`) are jointly satisfiable. -/
theorem b3_infinite_nonvacuous : ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite := by
  obtain ⟨B, _, hB3, hBinf, _, _⟩ := unit_error_example
  exact ⟨B, hB3, hBinf⟩

/-- Joint non-vacuity witness for `erdos_41_partial_1129`. -/
theorem erdos_41_partial_1129_witness :
    ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
      Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) <
        1129 / 1000 := by
  obtain ⟨A, hA3, hAinf⟩ := b3_infinite_nonvacuous
  exact ⟨A, hA3, hAinf, erdos_41_partial_1129 A hA3 hAinf⟩

end Erdos41
