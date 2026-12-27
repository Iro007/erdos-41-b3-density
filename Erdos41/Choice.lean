module

public import Erdos41.Energy

/-! Choosing one of several zero-mean increments at each node. -/

@[expose] public section
noncomputable section
namespace Erdos41
open AddMonoidAlgebra Finset

def firstOrder (f v : Weight) : ℝ :=
  (corr f * (f*rev v + v*rev f)).coeff 0

theorem firstOrder_sum {ι : Type*} (s : Finset ι) (v : ι → Weight)
    (f : Weight) (hz : ∑ i ∈ s, v i = 0) : ∑ i ∈ s, firstOrder f (v i) = 0 := by
  unfold firstOrder
  rw [← eval_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← map_sum, ← sum_mul, hz]
  simp

private theorem expand (f v : Weight) :
    energy (f+v) = energy f + 2 * firstOrder f v + 2 * mass₂ (f*v) +
      mass₂ (f*rev v + v*rev f + corr v) := by
  let z := f * rev v + v * rev f
  have hz : rev z = z := by
    simp only [z, map_add, map_mul, rev_rev]
    ring
  have h : corr (corr (f+v)) = corr (corr f) + (corr f * z + corr f * z) +
      (corr (f*v) + corr (f*v)) + corr (z + corr v) := by
    simp only [corr, map_add, map_mul, rev_rev, z]
    ring
  unfold energy mass₂
  rw [h]
  simp only [coeff_add, Finsupp.add_apply, z, firstOrder]
  ring

theorem energy_variation (f v : Weight) :
    energy (f+v) ≤ energy f + 2 * firstOrder f v + 8 * mass₂ (f*v) + 3 * energy v := by
  rw [expand]
  have ha : mass₂ (f * rev v) = mass₂ (f*v) := by simp [mass₂]
  have hb : mass₂ (v * rev f) = mass₂ (f*v) := by simp [mass₂, mul_comm]
  have hc := mass₂_add_three (f*rev v) (v*rev f) (corr v)
  rw [ha, hb, ← energy] at hc
  linarith

theorem energy_step (f v : Weight) (h : firstOrder f v ≤ 0) :
    energy (f+v) ≤ energy f + 8 * mass₂ (f*v) + 3 * energy v := by
  linarith [energy_variation f v]

/-- At each step take a choice whose first variation has nonpositive sign. -/
theorem choose_increments {ι J : Type*} [Fintype J] [Nonempty J] (s : Finset ι)
    (v : ι → J → Weight) (hz : ∀ i, ∑ j, v i j = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i j, energy (v i j) ≤ B) :
    ∃ z : ι → J, energy (∑ i ∈ s, v i (z i)) ≤ 16 * (s.card : ℝ)^2 * B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨fun _ ↦ j, by simp [energy, mass₂, corr]⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz'⟩ := ih
    let f := ∑ a ∈ s, v a (z a)
    have hsum := firstOrder_sum univ (v i) f (hz i)
    obtain ⟨j, _, hj⟩ := exists_le_of_sum_le univ_nonempty
      (g := fun _ : J ↦ (0:ℝ)) (by simpa only [sum_const_zero] using hsum.le)
    refine ⟨Function.update z i j, ?_⟩
    rw [sum_insert hi, Function.update_self, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_comm (v i j)]
    have hu : (∑ a ∈ s, v a (Function.update z i j a)) = f := by
      refine sum_congr rfl fun a ha ↦ ?_
      rw [Function.update_of_ne (show a ≠ i by rintro rfl; contradiction)]
    rw [hu]
    have hcs := (mass₂_mul_sq f (v i j)).trans
      (mul_le_mul hz' (hb i j) (energy_nonneg _) (by positivity))
    have hmul : mass₂ (f * v i j) ≤ 4 * s.card * B := by
      apply le_of_sq_le_sq _ (by positivity)
      exact hcs.trans_eq (by ring)
    refine (energy_step f (v i j) hj).trans ?_
    change energy f ≤ _ at hz'
    linarith [hb i j]

#print axioms choose_increments
end Erdos41
