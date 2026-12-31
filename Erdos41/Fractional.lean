module

public import Erdos41.Growth

/-! All three entries range independently, and all eight sign patterns are allowed. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

def signed (a : Bool) (x : ℕ) : ℤ := if a then -(x:ℤ) else x

def triples (w : ℕ → ℝ) (B : ℕ) (a b c : Bool) (t : ℤ) : ℝ :=
  ∑ x ∈ range (B+1), ∑ y ∈ range (B+1), ∑ z ∈ range (B+1),
    if signed a x + signed b y + signed c z = t then w x * w y * w z else 0

def sectionWeight (w : ℕ → ℝ) (B : ℕ) : Weight :=
  ∑ x ∈ range (B+1), single (x:ℤ) (w x)

private theorem oriented (w : ℕ → ℝ) (B : ℕ) (a : Bool) :
    orient a (sectionWeight w B) = ∑ x ∈ range (B+1), single (signed a x) (w x) := by
  rw [sectionWeight, orient_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  cases a with
  | false => rfl
  | true =>
    ext t
    simp [orient, signed, coeff_single, Finsupp.single_apply, neg_eq_iff_eq_neg]

theorem expand_triples (w : ℕ → ℝ) (B : ℕ) (a b c : Bool) (t : ℤ) :
    triples w B a b c t = (orient a (sectionWeight w B) * orient b (sectionWeight w B) *
      orient c (sectionWeight w B)).coeff t := by
  rw [oriented, oriented, oriented, sum_mul, sum_mul, eval_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum _ _ (single (signed a x) (w x) : Weight), sum_mul, eval_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum, eval_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [single_mul_single, single_mul_single, coeff_single, Finsupp.single_apply]

def Below (f g : Weight) : Prop := ∀ x, 0 ≤ f.coeff x ∧ f.coeff x ≤ g.coeff x

theorem Below.sign {f g : Weight} (h : Below f g) (b : Bool) :
    Below (orient b f) (orient b g) := by
  intro t
  cases b
  · exact h t
  · simpa [orient] using h (-t)

theorem Below.mul {f g u v : Weight} (h : Below f g) (j : Below u v) :
    Below (f*u) (g*v) := by
  intro t
  rw [coeff_mul_apply_left, coeff_mul_apply_left, Finsupp.sum, Finsupp.sum]
  refine ⟨sum_nonneg fun i _ ↦ mul_nonneg (h i).1 (j _).1, ?_⟩
  have hs : f.coeff.support ⊆ g.coeff.support := by
    intro i hi
    have hp := lt_of_le_of_ne (h i).1 (Finsupp.mem_support_iff.mp hi).symm
    exact Finsupp.mem_support_iff.mpr (hp.trans_le (h i).2).ne'
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦
    mul_nonneg ((h i).1.trans (h i).2) ((j _).1.trans (j _).2))
  exact sum_le_sum fun i _ ↦ mul_le_mul (h i).2 (j _).2 (j _).1 ((h i).1.trans (h i).2)

theorem dominated (B : ℕ) : Below (sectionWeight weight B) (partialWeight (B+1)) := by
  intro t
  have hn (n : ℕ) : 0 ≤ (layer n).coeff t := by
    rw [layer, points, eval_sum]
    refine sum_nonneg fun i _ ↦ ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · exact (amp_pos ..).le
    · exact le_rfl
  rw [sectionWeight, eval_sum, partialWeight, eval_sum]
  by_cases h : ∃ i ∈ range (B+1), (i:ℤ) = t
  · obtain ⟨i, hi, rfl⟩ := h
    simp only [coeff_single, Finsupp.single_apply, Int.ofNat_inj, sum_ite_eq', hi, ↓reduceIte]
    refine ⟨(weight_bounds _).1, ?_⟩
    rw [weight, partialWeight, eval_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hi)) (fun n _ _ ↦ hn n)
  · rw [sum_eq_zero]
    · exact ⟨le_rfl, sum_nonneg fun n _ ↦ hn n⟩
    · intro i hi
      rw [coeff_single, Finsupp.single_apply, ite_eq_right (fun ht ↦ h ⟨i, hi, ht⟩)]

theorem weight_triples (B : ℕ) (a b c : Bool) (t : ℤ) :
    triples weight B a b c t ≤ 4096*C := by
  rw [expand_triples]
  have h := dominated B
  exact (((((h.sign a).mul (h.sign b)).mul (h.sign c)) t).2.trans
    (le_abs_self _)).trans (signed_bound ..)

theorem fractional :
    ∃ w : ℕ → ℝ, w 0 = 0 ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ N : ℕ, 16777216 ≤ N →
        (N:ℝ) ≤ (16777216:ℝ)^2 * (count w N)^3 ∧ (count w N)^3 ≤ 8*N) ∧
      ∀ B a b c t, triples w B a b c t ≤ 2^44 := by
  refine ⟨weight, weight_zero, weight_bounds, ?_, ?_⟩
  · simpa only [Q_def, Nat.cast_ofNat] using growth
  · intro B a b c t
    refine (weight_triples ..).trans ?_
    norm_num [C]

#print axioms fractional
end Erdos41
