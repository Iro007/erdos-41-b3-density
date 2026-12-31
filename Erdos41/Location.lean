module

public import Erdos41.Interpolation

/-! The missing bands for differences place every nonzero signed triple coefficient
between the scales of the smallest and largest layer. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

theorem Q_big : 10 ≤ Q := by rw [Q_def]; decide

theorem Q_le {i j : ℕ} (h : i ≤ j) : Q^i ≤ Q^j := pow_le_pow_right₀ Q_pos h

theorem Q_lt {i j : ℕ} (h : i < j) : 10*Q^i ≤ Q^j := by
  refine le_trans ?_ (Q_le h)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ Q_big

private theorem at_layer {a : Bool} {n : ℕ} {t : ℤ}
    (ht : (orient a (layer n)).coeff t ≠ 0) : t.natAbs ∈ (shell n).set := by
  have hp (x : ℤ) (hx : (layer n).coeff x ≠ 0) : x.natAbs ∈ (shell n).set := by
    unfold layer points at hx
    rw [eval_sum] at hx
    obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero hx
    rw [coeff_single, Finsupp.single_apply] at h
    split at h
    · rename_i he
      subst x
      simpa using hi
    · contradiction
  cases a with
  | false => exact hp t ht
  | true => simpa using hp (-t) (by simpa [orient] using ht)

private theorem pair_gap {x y : ℕ} {n k : ℕ}
    (hx : x ∈ (shell n).set) (hy : y ∈ (shell n).set) (h : k ≤ n) :
    y < x + Q^k ∨ x + 7*Q^k < y := by
  obtain hl | rfl := h.lt_or_eq
  · exact (shell n).sparse.gap _ hx _ hy _ hl
  · have := (shell k).sparse.loc _ hx
    have := (shell k).sparse.loc _ hy
    omega

private theorem no_cancel {x y z : ℤ} {n m k : ℕ} (h₁ : m ≤ n) (h₂ : k ≤ m)
    (hx : x.natAbs ∈ (shell n).set) (hy : y.natAbs ∈ (shell m).set)
    (hz : z.natAbs ∈ (shell k).set) :
    Q^k ≤ (x+y+z).natAbs ∧ (x+y+z).natAbs ≤ 9*Q^n := by
  have hx' := (shell n).sparse.loc _ hx
  have hy' := (shell m).sparse.loc _ hy
  have hz' := (shell k).sparse.loc _ hz
  have := Q_le h₂
  have := Q_le h₁
  constructor
  · obtain hl | rfl := h₁.lt_or_eq
    · have := Q_lt hl
      omega
    · have := pair_gap hx hy h₂
      have := pair_gap hy hx h₂
      omega
  · omega

theorem layer_location {n m k : ℕ} {a b c : Bool} {t : ℤ} (h₁ : m ≤ n) (h₂ : k ≤ m)
    (ht : (orient a (layer n) * orient b (layer m) * orient c (layer k)).coeff t ≠ 0) :
    Q^k ≤ t.natAbs ∧ t.natAbs ≤ 9*Q^n := by
  rw [coeff_mul_apply_left, Finsupp.sum] at ht
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ht
  have hv := left_ne_zero_of_mul hu
  have hz := at_layer (right_ne_zero_of_mul hu)
  rw [coeff_mul_apply_left, Finsupp.sum] at hv
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hv
  have hr := no_cancel h₁ h₂ (at_layer (left_ne_zero_of_mul hx))
    (at_layer (right_ne_zero_of_mul hx)) hz
  rwa [show x + (-x+u) + (-u+t) = t by omega] at hr

/-- A pivot separating small and large layers, depending only on the target. -/
def Pivot (p d : ℕ) : Prop := (∀ k, Q^k ≤ d → k ≤ p) ∧ (∀ n, d ≤ 9*Q^n → p ≤ n)

theorem pivot_exists (d : ℕ) : ∃ p, Pivot p d := by
  classical
  have he : ∃ n : ℕ, d ≤ 9*Q^n := by
    refine ⟨d, ?_⟩
    have : d < Q^d := Nat.lt_pow_self (by have := Q_big; omega)
    omega
  refine ⟨Nat.find he, ?_, fun _ h ↦ Nat.find_min' he h⟩
  intro k hk
  by_contra! h
  have := Q_lt h
  have := Nat.find_spec he
  have := pow_pos Q_pos (Nat.find he)
  omega

end Erdos41
