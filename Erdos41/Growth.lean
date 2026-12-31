module

public import Erdos41.Summation

/-! A single weight on the natural numbers, compatible with all cutoffs. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

theorem Q_cube (n : ℕ) : ((256:ℝ)^n)^3 = (Q:ℝ)^n := by
  rw [← pow_mul, Nat.mul_comm n, pow_mul]
  norm_num [Q_def]

theorem shell_unique {i j x : ℕ} (hi : x ∈ (shell i).set) (hj : x ∈ (shell j).set) :
    i = j := by
  have := (shell i).sparse.loc _ hi
  have := (shell j).sparse.loc _ hj
  rcases lt_trichotomy i j with h | h | h
  · have := Q_lt h; omega
  · exact h
  · have := Q_lt h; omega

theorem layer_coeff (n x : ℕ) :
    (layer n).coeff x = if x ∈ (shell n).set then amp n n else 0 := by
  simp [layer, points, coeff_single, Finsupp.single_apply]

def weight (x : ℕ) : ℝ := (partialWeight (x+1)).coeff x

theorem weight_exact (x : ℕ) :
    weight x = ∑ n ∈ range (x+1), if x ∈ (shell n).set then amp n n else 0 := by
  simp_rw [weight, partialWeight, eval_sum, layer_coeff]

theorem in_shell_lt {n x : ℕ} (h : x ∈ (shell n).set) : n < x := by
  have := (shell n).sparse.loc _ h
  have : n < Q^n := Nat.lt_pow_self (by have := Q_big; omega)
  omega

theorem weight_at {n x : ℕ} (h : x ∈ (shell n).set) : weight x = amp n n := by
  rw [weight_exact, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_lt (in_shell_lt h))),
    ite_eq_left h]
  exact fun i _ hi ↦ ite_eq_right fun hx ↦ hi (shell_unique hx h)

theorem weight_bounds (x : ℕ) : 0 ≤ weight x ∧ weight x ≤ 1 := by
  by_cases hx : ∃ n, x ∈ (shell n).set
  · obtain ⟨n, hn⟩ := hx
    rw [weight_at hn]
    refine ⟨(amp_pos ..).le, (div_le_one (by have := R_pos; positivity : 0 < (R:ℝ)^n)).mpr ?_⟩
    exact pow_le_pow_left₀ (by positivity) (by norm_num [P, R_def]) _
  · have he : weight x = 0 := by
      rw [weight_exact]
      exact sum_eq_zero (fun i _ ↦ ite_eq_right fun h ↦ hx ⟨i, h⟩)
    simp [he]

theorem weight_zero : weight 0 = 0 := by
  rw [weight_exact]
  exact sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ (Nat.not_lt_zero _) (in_shell_lt h)

theorem weight_sum (n : ℕ) : ∑ x ∈ (shell n).set, weight x = (256:ℝ)^n := by
  rw [sum_congr rfl (fun _ h ↦ weight_at h), sum_const, (shell n).sparse.size, nsmul_eq_mul,
    Nat.cast_pow, amp, mul_div_cancel₀ _ (by have := R_pos; positivity : (R:ℝ)^n ≠ 0)]
  norm_num [P]

def count (w : ℕ → ℝ) (N : ℕ) : ℝ := ∑ x ∈ range (N+1), w x

private theorem mass_upper (N p : ℕ) (hp : N < Q^(p+1)) : count weight N ≤ 2 * 256^p := by
  have h (x : ℕ) (hx : x ∈ range (N+1)) :
      weight x ≤ ∑ n ∈ range (p+1), if x ∈ (shell n).set then weight x else 0 := by
    have h0 (i : ℕ) (hi : i ∈ range (p+1)) :
        (0:ℝ) ≤ if x ∈ (shell i).set then weight x else 0 := by
      split
      · exact (weight_bounds _).1
      · exact le_rfl
    by_cases hy : ∃ n, x ∈ (shell n).set
    · obtain ⟨n, hn⟩ := hy
      have h1 : n < p+1 := by
        by_contra! he
        have := Q_le he
        have := (shell n).sparse.loc _ hn
        have := mem_range.mp hx
        omega
      simpa only [ite_eq_left hn] using single_le_sum h0 (mem_range.mpr h1)
    · rw [weight_exact, sum_eq_zero fun i _ ↦ ite_eq_right (fun hi ↦ hy ⟨i, hi⟩)]
      simp
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun n ↦ (256:ℝ)^n) (fun n _ ↦ ?_)).trans ?_
  · rw [← sum_filter, ← weight_sum]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (mem_filter.mp hi).2)
      (fun _ _ _ ↦ (weight_bounds _).1)
  · clear hp h
    induction p with
    | zero => norm_num
    | succ p ih =>
      rw [sum_range_succ, pow_succ]
      linarith [show 0 < (256:ℝ)^p by positivity]

theorem growth (N : ℕ) (hN : Q ≤ N) :
    (N:ℝ) ≤ (Q:ℝ)^2 * count weight N ^ 3 ∧ count weight N ^ 3 ≤ 8*N := by
  classical
  have hex : ∃ n : ℕ, N < Q^n :=
    ⟨N, Nat.lt_pow_self (by have := Q_big; omega)⟩
  let p := Nat.find hex - 1
  have h0 : 1 < Nat.find hex := by
    by_contra! hle
    have h := Q_le hle
    rw [pow_one] at h
    exact (Nat.not_le_of_lt (Nat.find_spec hex)) (h.trans hN)
  have hlt : N < Q^(p+1) := by
    rw [show p+1 = Nat.find hex by unfold p; omega]
    exact Nat.find_spec hex
  have hle : Q^p ≤ N := le_of_not_gt (Nat.find_min hex (by unfold p; omega))
  have hlow : (256:ℝ)^(p-1) ≤ count weight N := by
    rw [← weight_sum]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (weight_bounds _).1)
    intro x hx
    have := (shell (p-1)).sparse.loc _ hx
    have := Q_lt (show p-1 < p by unfold p; omega)
    rw [mem_range]
    omega
  constructor
  · calc
      (N:ℝ) ≤ (Q:ℝ)^(p+1) := by exact_mod_cast hlt.le
      _ = (Q:ℝ)^2 * ((256:ℝ)^(p-1))^3 := by
        rw [Q_cube, ← pow_add, show 2+(p-1) = p+1 by unfold p; omega]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (2 * (256:ℝ)^p)^3 :=
        pow_le_pow_left₀ (by exact le_trans (by positivity) hlow) (mass_upper _ _ hlt) _
      _ = 8 * (Q:ℝ)^p := by rw [mul_pow, Q_cube]; norm_num
      _ ≤ 8 * (N:ℝ) := by gcongr; exact_mod_cast hle

#print axioms growth
end Erdos41
