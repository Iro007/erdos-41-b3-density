module

public import Erdos41.ClusterBounds
public import Erdos41.Finite
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Find

/-! Analytic and discrete-rank kernel lemmas for Erdos41.RankBound:
for every `B₃` set `A ⊆ ℕ` (unique unordered triple sums, repetitions allowed),
`liminf_{N → ∞} A(N) / N^(1/3) < 1129 / 1000`.

This formalizes and sharpens the asymmetric harmonic rank-kernel method of
`RANK.md` (beating both `1.1345` on `erdosproblemaday` and `< 1.133` in
`RANK.md`), using:
1. A sharp 3-piece Laurent minorant `F(v)` on the near-diagonal kernel
   (`K_* ≥ 21403 / 10000`, vs `2.08486` in `RANK.md`).
2. A closed-form geometric strip tangent decomposition (`q = 99 / 100`)
   eliminating all measure theory and integrals.
3. A pure-`Nat` fueled binary-tree + quadtree kernel certificate (`N₀ = 50`,
   2 refinement levels, 1671 leaves, zero `native_decide`, zero custom axioms). -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-! ## Section 1: Asymmetric penalty, contradiction setup, and shifted enumeration -/

/-- Asymmetric penalty kernel `P(z) = 1/z` for `z > 0`, `1/(4|z|)` for `z < 0`. -/
def asymP (z : ℝ) : ℝ :=
  if 0 < z then 1 / z else 1 / (4 * (-z))

theorem asymP_pos {z : ℝ} (hz : z ≠ 0) : 0 < asymP z := by
  unfold asymP
  split_ifs with h
  · positivity
  · have : 0 < -z := by linarith [lt_of_le_of_ne (not_lt.mp h) hz]
    positivity

theorem asymP_scale {z t : ℝ} (ht : 0 < t) : asymP (z / t) = t * asymP z := by
  unfold asymP
  have hiff : 0 < z / t ↔ 0 < z := div_pos_iff_of_pos_right ht
  by_cases h : 0 < z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    field_simp [ht.ne', h.ne']
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    by_cases hz : z = 0
    · simp [hz]
    · have : -z ≠ 0 := neg_ne_zero.mpr hz
      field_simp [ht.ne', this]

theorem ntuple_shift {A : Set ℕ} (hA : NtupleCondition A 3) (a₀ : ℕ) :
    NtupleCondition {x : ℕ | x + a₀ ∈ A} 3 := by
  intro I J hI hJ cI cJ hsum
  have hI' : ∀ i ∈ I.map (· + a₀), i ∈ A := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
    exact hI x hx
  have hJ' : ∀ j ∈ J.map (· + a₀), j ∈ A := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hj
    exact hJ y hy
  have hs' : (I.map (· + a₀)).sum = (J.map (· + a₀)).sum := by
    have aux (M : Multiset ℕ) : (M.map (· + a₀)).sum = M.sum + M.card * a₀ := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons x M ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
        ring
    rw [aux I, aux J, cI, cJ, hsum]
  have heq := hA _ _ hI' hJ' (by simpa using cI) (by simpa using cJ) hs'
  exact Multiset.map_injective (add_left_injective a₀) heq

theorem sum_inv_Icc_upper {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Icc 1 M, (1 : ℝ) / n ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hm1 : 1 ≤ k + 1 := by omega
      have hsplit : ∑ n ∈ Icc 1 (k + 2), (1 : ℝ) / n =
          (∑ n ∈ Icc 1 (k + 1), (1 : ℝ) / n) + (1 : ℝ) / (k + 2 : ℝ) := by
        rw [show Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp)]
        push_cast
        ring
      have hstep : (1 : ℝ) / (k + 2 : ℝ) ≤ Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ) := by
        have hpos1 : (0 : ℝ) < k + 1 := by positivity
        have hpos2 : (0 : ℝ) < k + 2 := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
        rw [Real.log_div hpos2.ne' hpos1.ne', inv_div] at hlog
        have hcalc : (1 : ℝ) - (k + 1 : ℝ) / (k + 2 : ℝ) = 1 / (k + 2 : ℝ) := by
          field_simp [hpos2.ne']; ring
        linarith
      have h1 := ih hm1
      have hcast1 : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; ring
      have hcast2 : ((k + 2 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
      rw [hcast1] at h1
      rw [hsplit, hcast2]
      linarith

theorem sum_inv_Icc_lower {W R : ℕ} (hW : 1 ≤ W) (hWR : W ≤ R) :
    Real.log (R + 1 : ℝ) - Real.log (W : ℝ) ≤ ∑ w ∈ Icc W R, (1 : ℝ) / w := by
  induction R with
  | zero => omega
  | succ m ih =>
    by_cases hwm : W = m + 1
    · rw [hwm]
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
      have hcalc : (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hpos1.ne']; ring
      have : Icc (m + 1) (m + 1) = {m + 1} := by ext x; simp
      rw [this, sum_singleton]
      linarith
    · have hle : W ≤ m := by omega
      have h1 := ih hle
      have hsplit : ∑ w ∈ Icc W (m + 1), (1 : ℝ) / w =
          (∑ w ∈ Icc W m, (1 : ℝ) / w) + (1 : ℝ) / (m + 1 : ℝ) := by
        rw [show Icc W (m + 1) = insert (m + 1) (Icc W m) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp)]
        push_cast; ring
      have hpos1 : (0 : ℝ) < m + 1 := by positivity
      have hpos2 : (0 : ℝ) < m + 2 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
      have hcalc : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        field_simp [hpos1.ne']; ring
      rw [hsplit, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
      linarith

theorem sum_inv_sq_le_two {M : ℕ} : ∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ m =>
    have htele (k : ℕ) : ∑ n ∈ Icc 2 (k + 1), (1 : ℝ) / (n : ℝ) ^ 2 ≤
        1 - (1 : ℝ) / (k + 1 : ℝ) := by
      induction k with
      | zero => simp
      | succ r ih =>
        have hsplit : ∑ n ∈ Icc 2 (r + 2), (1 : ℝ) / (n : ℝ) ^ 2 =
            (∑ n ∈ Icc 2 (r + 1), (1 : ℝ) / (n : ℝ) ^ 2) + (1 : ℝ) / ((r + 2 : ℝ) ^ 2) := by
          rw [show Icc 2 (r + 2) = insert (r + 2) (Icc 2 (r + 1)) by
            ext x; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp)]
          push_cast
          ring
        have hstep : (1 : ℝ) / ((r + 2 : ℝ) ^ 2) ≤
            (1 : ℝ) / (r + 1 : ℝ) - (1 : ℝ) / (r + 2 : ℝ) := by
          have h1 : (0 : ℝ) < r + 1 := by positivity
          have h2 : (0 : ℝ) < r + 2 := by positivity
          rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h2)]
          nlinarith
        rw [hsplit, show ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 by push_cast; ring]
        linarith
    have hsplit1 : ∑ n ∈ Icc 1 (m + 1), (1 : ℝ) / (n : ℝ) ^ 2 =
        1 + ∑ n ∈ Icc 2 (m + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [show Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      norm_num
    rw [hsplit1]
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (m + 1 : ℝ) := by positivity
    linarith [htele m]

/-! ## Section 2: Elementary `1 / w^5` telescoping and discrete rank-shifting -/

theorem inv_pow5_tele_bounds {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / (B : ℝ) ^ 4) ≤ ∑ w ∈ Ico A B, (1 : ℝ) / (w : ℝ) ^ 5 ∧
    ∑ w ∈ Ico A B, (1 : ℝ) / (w : ℝ) ^ 5 ≤
      1 / (A : ℝ) ^ 5 + (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / (B : ℝ) ^ 4) := by
  have step_lo (w : ℕ) (hw : 1 ≤ w) :
      (1 / 4 : ℝ) * (1 / (w : ℝ) ^ 4 - 1 / ((w : ℝ) + 1) ^ 4) ≤ 1 / (w : ℝ) ^ 5 := by
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have h1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
    have hdiff : ((w : ℝ) + 1) ^ 4 - (w : ℝ) ^ 4 =
        4 * (w : ℝ) ^ 3 + 6 * (w : ℝ) ^ 2 + 4 * (w : ℝ) + 1 := by ring
    have hle : 4 * (w : ℝ) ^ 3 + 6 * (w : ℝ) ^ 2 + 4 * (w : ℝ) + 1 ≤
        4 * ((w : ℝ) + 1) ^ 4 / (w : ℝ) := by
      rw [le_div_iff₀ hwp]
      nlinarith only [hwp, pow_pos hwp 2, pow_pos hwp 3, pow_pos hwp 4]
    rw [div_sub_div _ _ (pow_pos hwp 4).ne' (pow_pos h1 4).ne', one_mul, mul_one]
    rw [show (1 / 4 : ℝ) * ((((w : ℝ) + 1) ^ 4 - (w : ℝ) ^ 4) / ((w : ℝ) ^ 4 * ((w : ℝ) + 1) ^ 4)) =
      (((w : ℝ) + 1) ^ 4 - (w : ℝ) ^ 4) / (4 * (w : ℝ) ^ 4 * ((w : ℝ) + 1) ^ 4) by
        field_simp [hwp.ne', h1.ne']]
    rw [div_le_div_iff₀ (by positivity) (pow_pos hwp 5)]
    nlinarith only [hdiff, hwp, pow_pos hwp 2, pow_pos hwp 3, pow_pos hwp 4]
  have step_hi (w : ℕ) (hw : 1 ≤ w) :
      1 / ((w : ℝ) + 1) ^ 5 ≤ (1 / 4 : ℝ) * (1 / (w : ℝ) ^ 4 - 1 / ((w : ℝ) + 1) ^ 4) := by
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have h1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
    rw [div_sub_div _ _ (pow_pos hwp 4).ne' (pow_pos h1 4).ne', one_mul, mul_one]
    rw [show (1 / 4 : ℝ) * ((((w : ℝ) + 1) ^ 4 - (w : ℝ) ^ 4) / ((w : ℝ) ^ 4 * ((w : ℝ) + 1) ^ 4)) =
      (((w : ℝ) + 1) ^ 4 - (w : ℝ) ^ 4) / (4 * (w : ℝ) ^ 4 * ((w : ℝ) + 1) ^ 4) by
        field_simp [hwp.ne', h1.ne']]
    rw [div_le_div_iff₀ (pow_pos h1 5) (by positivity)]
    nlinarith only [hwp, pow_pos hwp 2, pow_pos hwp 3, pow_pos hwp 4]
  have htele (C D : ℕ) (hCD : C ≤ D) :
      ∑ w ∈ Ico C D, (1 / 4 : ℝ) * (1 / (w : ℝ) ^ 4 - 1 / ((w : ℝ) + 1) ^ 4) =
      (1 / 4 : ℝ) * (1 / (C : ℝ) ^ 4 - 1 / (D : ℝ) ^ 4) := by
    induction D with
    | zero =>
      have : C = 0 := by omega
      subst this; simp
    | succ d ih =>
      by_cases hCd : C = d + 1
      · subst hCd; simp
      · have hle : C ≤ d := by omega
        rw [show Ico C (d + 1) = insert d (Ico C d) by
          ext x; simp only [mem_Ico, mem_insert]; omega]
        rw [sum_insert (by simp), ih hle]
        push_cast
        ring
  constructor
  · rw [← htele A B hAB]
    exact sum_le_sum fun w hw ↦ step_lo w (hA.trans (mem_Ico.mp hw).1)
  · rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp
    · have hsplit : ∑ w ∈ Ico A B, (1 : ℝ) / (w : ℝ) ^ 5 =
          1 / (A : ℝ) ^ 5 + ∑ w ∈ Ico (A + 1) B, (1 : ℝ) / (w : ℝ) ^ 5 := by
        rw [show Ico A B = insert A (Ico (A + 1) B) by
          ext x; simp only [mem_Ico, mem_insert]; omega]
        rw [sum_insert (by simp)]
      have hshift : ∑ w ∈ Ico (A + 1) B, (1 : ℝ) / (w : ℝ) ^ 5 =
          ∑ w ∈ Ico A (B - 1), (1 : ℝ) / ((w : ℝ) + 1) ^ 5 := by
        refine sum_bij (fun w _ ↦ w - 1) ?_ ?_ ?_ ?_
        · intro w hw; simp only [mem_Ico] at hw ⊢; omega
        · intro w₁ hw₁ w₂ hw₂ he; simp only [mem_Ico] at hw₁ hw₂; omega
        · intro w hw; refine ⟨w + 1, ?_, by omega⟩; simp only [mem_Ico] at hw ⊢; omega
        · intro w hw
          have hw1 : 1 ≤ w := by have := (mem_Ico.mp hw).1; omega
          have : ((w - 1 : ℕ) : ℝ) + 1 = (w : ℝ) := by
            have : (w - 1) + 1 = w := by omega
            exact_mod_cast this
          rw [this]
      rw [hsplit, hshift]
      have hle_sum : ∑ w ∈ Ico A (B - 1), (1 : ℝ) / ((w : ℝ) + 1) ^ 5 ≤
          (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / ((B - 1 : ℕ) : ℝ) ^ 4) := by
        rw [← htele A (B - 1) (by omega)]
        exact sum_le_sum fun w hw ↦ step_hi w (hA.trans (mem_Ico.mp hw).1)
      have hmon : (1 : ℝ) / (B : ℝ) ^ 4 ≤ 1 / ((B - 1 : ℕ) : ℝ) ^ 4 := by
        have hpos1 : (0 : ℝ) < (B - 1 : ℕ) := by exact_mod_cast (show 0 < B - 1 by omega)
        have hle1 : ((B - 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast (show B - 1 ≤ B by omega)
        exact one_div_le_one_div_of_le (pow_pos hpos1 4) (pow_le_pow_left₀ hpos1.le hle1 4)
      linarith

/-- Rank slice `{u ∈ [1, w] | α w < u ≤ β w}`. -/
def slice (α β : ℚ) (w : ℕ) : Finset ℕ :=
  (Icc 1 w).filter fun u ↦ (α : ℝ) * (w : ℝ) < (u : ℝ) ∧ (u : ℝ) ≤ (β : ℝ) * (w : ℝ)

theorem slice_card_err {α β : ℚ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    {w : ℕ} (_hw : 1 ≤ w) :
    |((slice α β w).card : ℝ) - ((β : ℝ) - α) * w| ≤ 2 := by
  have hαr : (0 : ℝ) ≤ α := by exact_mod_cast hα
  have hβr : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
  have hαβr : (α : ℝ) ≤ β := by exact_mod_cast hαβ
  have hwr : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  let lo := ⌊(α : ℝ) * w⌋₊
  let hi := ⌊(β : ℝ) * w⌋₊
  have heq : slice α β w = Ioc lo hi := by
    ext u
    simp only [slice, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.floor_lt (mul_nonneg hαr hwr) |>.mpr h1,
             Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have hu1 : 1 ≤ u := by omega
      have hgt : (α : ℝ) * w < u := (Nat.floor_lt (mul_nonneg hαr hwr)).mp h1
      have hle : (u : ℝ) ≤ (β : ℝ) * w :=
        (Nat.cast_le.mpr h2).trans (Nat.floor_le (mul_nonneg (hαr.trans hαβr) hwr))
      have huw : u ≤ w := by
        have : (u : ℝ) ≤ w := by nlinarith
        exact_mod_cast this
      exact ⟨⟨hu1, huw⟩, hgt, hle⟩
  have hl_le : lo ≤ hi := Nat.floor_mono (mul_le_mul_of_nonneg_right hαβr hwr)
  have hcard : ((slice α β w).card : ℝ) = (hi : ℝ) - lo := by
    rw [heq, Nat.card_Ioc, Nat.cast_sub hl_le]
  have hlo1 : (α : ℝ) * w - 1 < lo := Nat.sub_one_lt_floor _
  have hlo2 : (lo : ℝ) ≤ (α : ℝ) * w := Nat.floor_le (mul_nonneg hαr hwr)
  have hhi1 : (β : ℝ) * w - 1 < hi := Nat.sub_one_lt_floor _
  have hhi2 : (hi : ℝ) ≤ (β : ℝ) * w := Nat.floor_le (mul_nonneg (hαr.trans hαβr) hwr)
  rw [hcard, abs_le]
  constructor <;> linarith

theorem sum_inv_band_le' {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    ∑ u ∈ (Icc 1 M).filter (fun u : ℕ ↦ c * M < u), (1 : ℝ) / u ≤ 1 + Real.log (1 / c) := by
  let lo := ⌊c * M⌋₊ + 1
  have hsub : (Icc 1 M).filter (fun u : ℕ ↦ c * M < u) ⊆ Icc lo M := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    have hlt := (Nat.floor_lt (mul_nonneg hc.le (Nat.cast_nonneg M))).mpr h2
    exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp h1).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  by_cases hle : lo ≤ M
  · have hpos_lo : (0 : ℝ) < lo := by exact_mod_cast (show 0 < lo by omega)
    have hlo_gt : c * M < lo := by exact_mod_cast (Nat.lt_floor_add_one (c * M))
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hsplit : ∑ u ∈ Icc lo M, (1 : ℝ) / u =
        1 / (lo : ℝ) + ∑ u ∈ Icc (lo + 1) M, (1 : ℝ) / u := by
      rw [show Icc lo M = insert lo (Icc (lo + 1) M) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
    have h1 : 1 / (lo : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ lo := by exact_mod_cast (show 1 ≤ lo by omega)
      exact div_le_one_of_le₀ this hpos_lo.le
    have htail : ∑ u ∈ Icc (lo + 1) M, (1 : ℝ) / u ≤ Real.log (M : ℝ) - Real.log (lo : ℝ) := by
      have aux : ∀ K : ℕ, lo ≤ K →
          ∑ u ∈ Icc (lo + 1) K, (1 : ℝ) / u ≤ Real.log (K : ℝ) - Real.log (lo : ℝ) := by
        intro K hK
        induction K with
        | zero => omega
        | succ m ih =>
          by_cases heq : lo = m + 1
          · rw [heq]
            have h0 : Icc (m + 1 + 1) (m + 1) = ∅ := by ext x; simp
            rw [h0, sum_empty]; simp
          · have hih := ih (by omega)
            have hsp : ∑ u ∈ Icc (lo + 1) (m + 1), (1 : ℝ) / u =
                (∑ u ∈ Icc (lo + 1) m, (1 : ℝ) / u) + 1 / (m + 1 : ℝ) := by
              rw [show Icc (lo + 1) (m + 1) = insert (m + 1) (Icc (lo + 1) m) by
                ext x; simp only [mem_Icc, mem_insert]; omega]
              rw [sum_insert (by simp)]
              push_cast; ring
            have hp1 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
            have hp2 : (0 : ℝ) < m + 1 := by positivity
            have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
            rw [Real.log_div hp2.ne' hp1.ne', inv_div] at hlog
            have : (1 : ℝ) - (m : ℝ) / (m + 1 : ℝ) = 1 / (m + 1 : ℝ) := by
              field_simp [hp2.ne']; ring
            rw [hsp]
            push_cast
            linarith
      exact aux M hle
    have hrat : (M : ℝ) / lo ≤ 1 / c := by
      rw [div_le_div_iff₀ hpos_lo hc]; linarith
    have hlog_le : Real.log (M : ℝ) - Real.log (lo : ℝ) ≤ Real.log (1 / c) := by
      rw [← Real.log_div hM_pos.ne' hpos_lo.ne']
      exact Real.log_le_log (div_pos hM_pos hpos_lo) hrat
    linarith
  · have : Icc lo M = ∅ := by ext x; simp; omega
    rw [this, sum_empty]
    have : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc hc1)
    linarith

private theorem slice_zero_term_bd {g : ℕ → ℝ} {β : ℚ} {W₀ R u : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hW₀ : 1 ≤ W₀) (hR : W₀ ≤ R)
    (hg : ∀ u : ℕ, 1 ≤ u → 0 ≤ g u ∧ g u ≤ (u : ℝ) ^ 3)
    (hu : u ∈ Icc 1 R) :
    let Au := max W₀ ⌈(u : ℝ) / β⌉₊
    let main := (β : ℝ) ^ 4 / 4 * (g u / (u : ℝ) ^ 4)
    |g u * (∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5) -
     (if (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u then main else 0)| ≤
    (if (u : ℝ) ≤ (β : ℝ) * R then 16 / (u : ℝ) ^ 2 + g u / (4 * ((R : ℝ) + 1) ^ 4) else 0) +
    (if u < W₀ then g u / (W₀ : ℝ) ^ 4 else 0) := by
  have hβr0 : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hβr1 : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  dsimp only
  set Au := max W₀ ⌈(u : ℝ) / β⌉₊
  set main := (β : ℝ) ^ 4 / 4 * (g u / (u : ℝ) ^ 4)
  have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
  have huR : u ≤ R := (mem_Icc.mp hu).2
  have hgu := hg u hu1
  have hup : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  by_cases hhi : (u : ℝ) ≤ (β : ℝ) * R
  · have hAu_le : Au ≤ R + 1 := by
      dsimp [Au]
      refine max_le (by omega) ?_
      have h1 : ⌈(u : ℝ) / β⌉₊ ≤ R := Nat.ceil_le.mpr ((div_le_iff₀ hβr0).mpr (by linarith))
      exact Nat.le_succ_of_le h1
    have htele := inv_pow5_tele_bounds (hW₀.trans (le_max_left W₀ _)) hAu_le
    have hAu_pos : (0 : ℝ) < Au := by
      have : 0 < Au := lt_of_lt_of_le (by omega : 0 < W₀) (le_max_left W₀ _)
      exact_mod_cast this
    have hAu_ge_ub : (u : ℝ) / β ≤ Au := by
      have h1 : (u : ℝ) / β ≤ (⌈(u : ℝ) / β⌉₊ : ℝ) := Nat.le_ceil ((u : ℝ) / β)
      have h2 : ⌈(u : ℝ) / β⌉₊ ≤ Au := le_max_right W₀ ⌈(u : ℝ) / β⌉₊
      exact h1.trans (Nat.cast_le.mpr h2)
    have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    by_cases huW : W₀ ≤ u
    · have hAu_eq : Au = ⌈(u : ℝ) / β⌉₊ := by
        dsimp [Au]
        apply max_eq_right
        have h1 : (W₀ : ℝ) ≤ (u : ℝ) / β := by
          have h1' : (W₀ : ℝ) ≤ u := by exact_mod_cast huW
          have h2' : (u : ℝ) ≤ (u : ℝ) / β := (le_div_iff₀ hβr0).mpr (by nlinarith)
          linarith
        exact_mod_cast (h1.trans (Nat.le_ceil ((u : ℝ) / β)))
      have hAu_lt : (Au : ℝ) < (u : ℝ) / β + 1 := by
        rw [hAu_eq]
        exact Nat.ceil_lt_add_one (by positivity)
      have hdiff_pow4 : 0 ≤ (β : ℝ) ^ 4 / (u : ℝ) ^ 4 - 1 / (Au : ℝ) ^ 4 ∧
          (β : ℝ) ^ 4 / (u : ℝ) ^ 4 - 1 / (Au : ℝ) ^ 4 ≤ 15 * (β : ℝ) ^ 5 / (u : ℝ) ^ 5 := by
        have hx_ge1 : (1 : ℝ) ≤ (u : ℝ) / β := by
          have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
          exact (le_div_iff₀ hβr0).mpr (by nlinarith)
        have h1 : (β : ℝ) ^ 4 / (u : ℝ) ^ 4 = 1 / ((u : ℝ) / β) ^ 4 := by
          field_simp [hup.ne', hβr0.ne']
        rw [h1]
        constructor
        · exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos (by positivity) 4)
            (pow_le_pow_left₀ (by positivity) hAu_ge_ub 4))
        · have h2 : 1 / ((u : ℝ) / β) ^ 4 - 1 / (Au : ℝ) ^ 4 ≤
              1 / ((u : ℝ) / β) ^ 4 - 1 / ((u : ℝ) / β + 1) ^ 4 := by
            have := one_div_le_one_div_of_le (pow_pos hAu_pos 4)
              (pow_le_pow_left₀ hAu_pos.le hAu_lt.le 4)
            linarith
          refine h2.trans ?_
          set x : ℝ := (u : ℝ) / β
          have hx_pos : 0 < x := by positivity
          have h3 : 1 / x ^ 4 - 1 / (x + 1) ^ 4 =
              ((x + 1) ^ 4 - x ^ 4) / (x ^ 4 * (x + 1) ^ 4) := by
            rw [div_sub_div _ _ (pow_pos hx_pos 4).ne' (pow_pos (by positivity) 4).ne',
              one_mul, mul_one]
          rw [h3, show 15 * (β : ℝ) ^ 5 / (u : ℝ) ^ 5 = 15 / x ^ 5 by
            dsimp [x]; field_simp [hup.ne', hβr0.ne']]
          rw [div_le_div_iff₀ (by positivity) (pow_pos hx_pos 5)]
          nlinarith only [hx_ge1, pow_pos hx_pos 2, pow_pos hx_pos 3, pow_pos hx_pos 4,
            pow_pos hx_pos 5]
      have hinv5 : 1 / (Au : ℝ) ^ 5 ≤ 1 / (u : ℝ) ^ 5 := by
        have h1 : (u : ℝ) ≤ Au :=
          ((le_div_iff₀ hβr0).mpr (by nlinarith)).trans hAu_ge_ub
        exact one_div_le_one_div_of_le (pow_pos hup 5) (pow_le_pow_left₀ hup.le h1 5)
      have hgu_err1 : g u * ((1 / 4 : ℝ) * ((β : ℝ) ^ 4 / (u : ℝ) ^ 4 - 1 / (Au : ℝ) ^ 4)) ≤
          15 / (u : ℝ) ^ 2 := by
        calc
          g u * ((1 / 4 : ℝ) * ((β : ℝ) ^ 4 / (u : ℝ) ^ 4 - 1 / (Au : ℝ) ^ 4))
              ≤ (u : ℝ) ^ 3 * ((1 / 4 : ℝ) * (15 * (β : ℝ) ^ 5 / (u : ℝ) ^ 5)) :=
                mul_le_mul hgu.2 (mul_le_mul_of_nonneg_left hdiff_pow4.2 (by norm_num))
                  (mul_nonneg (by norm_num) hdiff_pow4.1) (by positivity)
          _ ≤ (u : ℝ) ^ 3 * (15 / (u : ℝ) ^ 5) := by
                have hβ5 : (β : ℝ) ^ 5 ≤ 1 := pow_le_one₀ hβr0.le hβr1
                have hnum : (1 / 4 : ℝ) * (15 * (β : ℝ) ^ 5) ≤ 15 := by nlinarith
                have hfrac : (1 / 4 : ℝ) * (15 * (β : ℝ) ^ 5 / (u : ℝ) ^ 5) =
                    ((1 / 4 : ℝ) * (15 * (β : ℝ) ^ 5)) / (u : ℝ) ^ 5 := by ring
                rw [hfrac]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity)
          _ = 15 / (u : ℝ) ^ 2 := by field_simp [hup.ne']
      have hgu_err2 : g u * (1 / (Au : ℝ) ^ 5) ≤ 1 / (u : ℝ) ^ 2 := by
        calc
          g u * (1 / (Au : ℝ) ^ 5) ≤ (u : ℝ) ^ 3 * (1 / (u : ℝ) ^ 5) :=
            mul_le_mul hgu.2 hinv5 (by positivity) (by positivity)
          _ = 1 / (u : ℝ) ^ 2 := by field_simp [hup.ne']
      simp only [ite_eq_left (⟨hhi, huW⟩ : (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u),
        ite_eq_left hhi, ite_eq_right (not_lt.mpr huW), add_zero]
      have hmain_eq : main = g u * ((1 / 4 : ℝ) * ((β : ℝ) ^ 4 / (u : ℝ) ^ 4)) := by
        dsimp [main]; ring
      rw [hmain_eq, abs_le]
      have hlo := mul_le_mul_of_nonneg_left htele.1 hgu.1
      have hhi_t := mul_le_mul_of_nonneg_left htele.2 hgu.1
      change g u * ((1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R + 1 : ℕ) : ℝ) ^ 4)) ≤
        g u * ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 at hlo
      change g u * ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 ≤
        g u * (1 / (Au : ℝ) ^ 5 + (1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R + 1 : ℕ) : ℝ) ^ 4)) at hhi_t
      have hnn_gu : 0 ≤ g u := hgu.1
      have hlo' : g u * (1 / 4 * (1 / (Au : ℝ) ^ 4)) - g u / (4 * ((R : ℝ) + 1) ^ 4) ≤
          g u * ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 := by
        have : g u * (1 / 4 * (1 / (Au : ℝ) ^ 4 - 1 / ((R + 1 : ℕ) : ℝ) ^ 4)) =
            g u * (1 / 4 * (1 / (Au : ℝ) ^ 4)) - g u / (4 * ((R : ℝ) + 1) ^ 4) := by
          push_cast; field_simp [hR1_pos.ne']
        linarith [hlo]
      have hhi' : g u * ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 ≤
          g u * (1 / (Au : ℝ) ^ 5) + g u * (1 / 4 * (1 / (Au : ℝ) ^ 4)) -
            g u / (4 * ((R : ℝ) + 1) ^ 4) := by
        have : g u * (1 / (Au : ℝ) ^ 5 + 1 / 4 * (1 / (Au : ℝ) ^ 4 - 1 / ((R + 1 : ℕ) : ℝ) ^ 4)) =
            g u * (1 / (Au : ℝ) ^ 5) + g u * (1 / 4 * (1 / (Au : ℝ) ^ 4)) -
              g u / (4 * ((R : ℝ) + 1) ^ 4) := by
          push_cast; field_simp [hR1_pos.ne']; ring
        linarith [hhi_t]
      have hdiff_eq : g u * (1 / 4 * ((β : ℝ) ^ 4 / (u : ℝ) ^ 4)) -
          g u * (1 / 4 * (1 / (Au : ℝ) ^ 4)) =
          g u * (1 / 4 * ((β : ℝ) ^ 4 / (u : ℝ) ^ 4 - 1 / (Au : ℝ) ^ 4)) := by ring
      have hdiff_nn : 0 ≤ g u * (1 / 4 * ((β : ℝ) ^ 4 / (u : ℝ) ^ 4 - 1 / (Au : ℝ) ^ 4)) :=
        mul_nonneg hnn_gu (mul_nonneg (by norm_num) hdiff_pow4.1)
      have h16 : (15 : ℝ) / (u : ℝ) ^ 2 + 1 / (u : ℝ) ^ 2 = 16 / (u : ℝ) ^ 2 := by ring
      constructor <;> linarith [hlo', hhi', hdiff_eq, hdiff_nn, hgu_err1, hgu_err2, h16,
        (show 0 ≤ g u / (4 * ((R : ℝ) + 1) ^ 4) from div_nonneg hnn_gu (by positivity)),
        (show 0 ≤ 15 / (u : ℝ) ^ 2 by positivity),
        (show 0 ≤ 1 / (u : ℝ) ^ 2 by positivity)]
    · have hu_lt : u < W₀ := Nat.lt_of_not_ge huW
      simp only [ite_eq_right (show ¬ ((u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u) by omega),
        ite_eq_left hhi, ite_eq_left hu_lt, sub_zero]
      have hsum_nn : 0 ≤ ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 :=
        sum_nonneg fun _ _ ↦ by positivity
      rw [abs_of_nonneg (mul_nonneg hgu.1 hsum_nn)]
      have hW_le_Au : (W₀ : ℝ) ≤ Au := by exact_mod_cast (le_max_left W₀ _)
      have h1 : 1 / (Au : ℝ) ^ 4 ≤ 1 / (W₀ : ℝ) ^ 4 :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show 0 < W₀ by omega)) 4)
          (pow_le_pow_left₀ (by positivity) hW_le_Au 4)
      have h2 : 1 / (Au : ℝ) ^ 5 ≤ 1 / (u : ℝ) ^ 5 := by
        have : (u : ℝ) ≤ Au :=
          ((le_div_iff₀ hβr0).mpr (by nlinarith)).trans hAu_ge_ub
        exact one_div_le_one_div_of_le (pow_pos hup 5) (pow_le_pow_left₀ hup.le this 5)
      have hgu_err2 : g u * (1 / (Au : ℝ) ^ 5) ≤ 1 / (u : ℝ) ^ 2 := by
        calc
          g u * (1 / (Au : ℝ) ^ 5) ≤ (u : ℝ) ^ 3 * (1 / (u : ℝ) ^ 5) :=
            mul_le_mul hgu.2 h2 (by positivity) (by positivity)
          _ = 1 / (u : ℝ) ^ 2 := by field_simp [hup.ne']
      have hhi_t := mul_le_mul_of_nonneg_left htele.2 hgu.1
      have hbd1 : g u * ((1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R : ℝ) + 1) ^ 4)) ≤
          g u / (W₀ : ℝ) ^ 4 := by
        have hnn : 0 ≤ 1 / ((R : ℝ) + 1) ^ 4 := by positivity
        have hstep : (1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R : ℝ) + 1) ^ 4) ≤
            1 / (W₀ : ℝ) ^ 4 := by nlinarith [h1, hnn, (show 0 ≤ 1 / (W₀ : ℝ) ^ 4 by positivity)]
        calc g u * ((1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R : ℝ) + 1) ^ 4))
            ≤ g u * (1 / (W₀ : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hstep hgu.1
          _ = g u / (W₀ : ℝ) ^ 4 := by ring
      have hnn_gu : 0 ≤ g u := hgu.1
      change g u * ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 ≤
        g u * (1 / (Au : ℝ) ^ 5 + (1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R + 1 : ℕ) : ℝ) ^ 4)) at hhi_t
      have hhi' : g u * ∑ w ∈ Ico Au (R + 1), (1 : ℝ) / (w : ℝ) ^ 5 ≤
          g u * (1 / (Au : ℝ) ^ 5) +
            g u * ((1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R : ℝ) + 1) ^ 4)) := by
        have : g u * (1 / (Au : ℝ) ^ 5 + (1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R + 1 : ℕ) : ℝ) ^ 4)) =
            g u * (1 / (Au : ℝ) ^ 5) +
              g u * ((1 / 4 : ℝ) * (1 / (Au : ℝ) ^ 4 - 1 / ((R : ℝ) + 1) ^ 4)) := by
          push_cast; ring
        linarith [hhi_t]
      have h16 : (15 : ℝ) / (u : ℝ) ^ 2 + 1 / (u : ℝ) ^ 2 = 16 / (u : ℝ) ^ 2 := by ring
      linarith [hhi', hgu_err2, hbd1, h16,
        (show 0 ≤ 15 / (u : ℝ) ^ 2 by positivity),
        (show 0 ≤ g u / (4 * ((R : ℝ) + 1) ^ 4) from div_nonneg hnn_gu (by positivity))]
  · have hempty : Ico Au (R + 1) = ∅ := by
      ext w; simp only [mem_Ico, notMem_empty, iff_false, not_and_or, not_le, not_lt]
      by_contra! hw
      have : (u : ℝ) / β ≤ w :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right W₀ _).trans hw.1))
      have h1 : (u : ℝ) ≤ (β : ℝ) * w := by have := (div_le_iff₀ hβr0).mp this; linarith
      have h2 : (w : ℝ) ≤ R := by exact_mod_cast (show w ≤ R by omega)
      nlinarith
    rw [hempty, sum_empty, mul_zero]
    simp only [ite_eq_right (show ¬ ((u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u) from fun h ↦ hhi h.1),
      ite_eq_right hhi, sub_zero, abs_zero, zero_add]
    have hnn_gu : 0 ≤ g u := hgu.1
    split_ifs <;> first | exact le_rfl | exact div_nonneg hnn_gu (by positivity)

/-- Unified weighted rank-shifting lemma: for any `g : ℕ → ℝ` with `0 ≤ g u ≤ u^3`
for all `u ≥ 1`, and any `0 < β ≤ 1`,
`∑_{w ∈ [W₀, R]} (1/w^2) ∑_{u ∈ slice 0 β w} g(u)/w^3` equals
`(β^4 / 4) * ∑_{u ∈ [W₀, R]} g(u)/u^4` up to an absolute constant `C` (depending on `β`). -/
private theorem slice_zero_weighted_shift {g : ℕ → ℝ} {β : ℚ} {W₀ : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hW₀ : 1 ≤ W₀)
    (hg : ∀ u : ℕ, 1 ≤ u → 0 ≤ g u ∧ g u ≤ (u : ℝ) ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, W₀ ≤ R →
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice 0 β w, g u / (w : ℝ) ^ 3) -
       ((β : ℝ) ^ 4 / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4| ≤ C := by
  have hβr0 : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hβr1 : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  refine ⟨40 + Real.log (1 / (β : ℝ)), by
    have : 0 ≤ Real.log (1 / (β : ℝ)) := Real.log_nonneg (one_le_one_div hβr0 hβr1)
    linarith, ?_⟩
  intro R hR
  -- Swap sums: lhs = ∑ u ∈ Icc 1 R, g u * ∑ w ∈ (Icc W₀ R).filter (u ≤ β * w), 1 / w^5
  have hswap : ∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice 0 β w, g u / (w : ℝ) ^ 3 =
      ∑ u ∈ Icc 1 R, g u * ∑ w ∈ (Icc W₀ R).filter (fun w : ℕ ↦ (u : ℝ) ≤ (β : ℝ) * w),
        (1 : ℝ) / (w : ℝ) ^ 5 := by
    have h1 : ∀ w ∈ Icc W₀ R,
        (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice 0 β w, g u / (w : ℝ) ^ 3 =
        ∑ u ∈ Icc 1 R, if (u : ℝ) ≤ (β : ℝ) * w then g u * (1 / (w : ℝ) ^ 5) else 0 := by
      intro w hw
      have hw1 := mem_Icc.mp hw
      have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      rw [mul_sum, ← sum_filter]
      have heq : slice 0 β w = (Icc 1 R).filter (fun u : ℕ ↦ (u : ℝ) ≤ (β : ℝ) * w) := by
        ext u
        simp only [slice, Rat.cast_zero, zero_mul, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, _, hle⟩
          have : (u : ℝ) ≤ R := by
            have hwR : (w : ℝ) ≤ R := by exact_mod_cast hw1.2
            nlinarith
          exact ⟨⟨h1, by exact_mod_cast this⟩, hle⟩
        · rintro ⟨⟨h1, _⟩, hle⟩
          have : (u : ℝ) ≤ w := by nlinarith
          exact ⟨⟨h1, by exact_mod_cast this⟩, by exact_mod_cast (show 0 < u by omega), hle⟩
      rw [heq]
      refine sum_congr rfl fun u _ ↦ ?_
      field_simp [hwpos.ne']
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_filter, mul_sum]
  rw [hswap]
  -- Define A_u := max W₀ ⌈u / β⌉₊
  let Wf (u : ℕ) := (Icc W₀ R).filter (fun w : ℕ ↦ (u : ℝ) ≤ (β : ℝ) * w)
  let Au (u : ℕ) := max W₀ ⌈(u : ℝ) / β⌉₊
  have hWf_eq (u : ℕ) : Wf u = Ico (Au u) (R + 1) := by
    ext w
    simp only [Wf, Au, mem_filter, mem_Icc, mem_Ico, max_le_iff, Nat.ceil_le]
    constructor
    · rintro ⟨⟨hw1, hw2⟩, hle⟩
      exact ⟨⟨hw1, (div_le_iff₀ hβr0).mpr (by linarith)⟩, by omega⟩
    · rintro ⟨⟨hw1, hw2⟩, hlt⟩
      exact ⟨⟨hw1, by omega⟩, by have := (div_le_iff₀ hβr0).mp hw2; linarith⟩
  -- For each u ∈ Icc 1 R, bound |g u * ∑_{w ∈ Wf u} 1/w^5 - (β^4/4) * g u / u^4|
  -- Separate into interior u ∈ [W₀, R] (where u / β ≥ W₀ since β ≤ 1) and boundary u < W₀
  let main := fun u : ℕ ↦ (β : ℝ) ^ 4 / 4 * (g u / (u : ℝ) ^ 4)
  have hterm_bd (u : ℕ) (hu : u ∈ Icc 1 R) :
      |g u * (∑ w ∈ Wf u, (1 : ℝ) / (w : ℝ) ^ 5) -
       (if (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u then main u else 0)| ≤
      (if (u : ℝ) ≤ (β : ℝ) * R then 16 / (u : ℝ) ^ 2 + g u / (4 * ((R : ℝ) + 1) ^ 4) else 0) +
      (if u < W₀ then g u / (W₀ : ℝ) ^ 4 else 0) := by
    rw [hWf_eq u]
    exact slice_zero_term_bd hβ0 hβ1 hW₀ hR hg hu
  -- Sum hterm_bd over u ∈ Icc 1 R
  have hsum_err : |(∑ u ∈ Icc 1 R, g u * ∑ w ∈ Wf u, (1 : ℝ) / (w : ℝ) ^ 5) -
      ∑ u ∈ Icc 1 R, (if (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u then main u else 0)| ≤
      32 + 1 + 1 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm_bd).trans ?_)
    rw [sum_add_distrib]
    have hE1 : ∑ u ∈ Icc 1 R, (if (u : ℝ) ≤ (β : ℝ) * R then 16 / (u : ℝ) ^ 2 else 0) ≤ 32 := by
      calc
        _ ≤ ∑ u ∈ Icc 1 R, 16 / (u : ℝ) ^ 2 :=
          sum_le_sum fun u _ ↦ by split_ifs; exact le_rfl; positivity
        _ = 16 * ∑ u ∈ Icc 1 R, (1 : ℝ) / (u : ℝ) ^ 2 := by rw [mul_sum]; congr 1; ext; ring
        _ ≤ 16 * 2 := mul_le_mul_of_nonneg_left sum_inv_sq_le_two (by norm_num)
        _ = 32 := by norm_num
    have hE2 : ∑ u ∈ Icc 1 R, (if (u : ℝ) ≤ (β : ℝ) * R then g u / (4 * ((R : ℝ) + 1) ^ 4) else 0) ≤ 1 := by
      calc
        _ ≤ ∑ u ∈ Icc 1 R, (R : ℝ) ^ 3 / (4 * ((R : ℝ) + 1) ^ 4) := by
          refine sum_le_sum fun u hu ↦ ?_
          split_ifs
          · have h1 : g u ≤ (u : ℝ) ^ 3 := (hg u (mem_Icc.mp hu).1).2
            have h2 : (u : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hu).2
            exact div_le_div_of_nonneg_right (h1.trans (pow_le_pow_left₀ (by positivity) h2 3))
              (by positivity)
          · positivity
        _ = (R : ℝ) * ((R : ℝ) ^ 3 / (4 * ((R : ℝ) + 1) ^ 4)) := by
          simp [Nat.card_Icc]
        _ ≤ 1 := by
          rw [mul_div_assoc', div_le_one (by positivity)]
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]
    have hE3 : ∑ u ∈ Icc 1 R, (if u < W₀ then g u / (W₀ : ℝ) ^ 4 else 0) ≤ 1 := by
      have hsub : (Icc 1 R).filter (· < W₀) ⊆ Icc 1 W₀ := fun u hu ↦
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2.le⟩
      rw [← sum_filter]
      calc
        _ ≤ ∑ _ ∈ Icc 1 W₀, (1 : ℝ) / W₀ := by
          refine (sum_le_sum fun u hu ↦ ?_).trans
            (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
          have h1 := (hg u (mem_Icc.mp (mem_filter.mp hu).1).1).2
          have h2 : (u : ℝ) ≤ W₀ := by exact_mod_cast (mem_filter.mp hu).2.le
          have hWp : (0 : ℝ) < W₀ := by exact_mod_cast (show 0 < W₀ by omega)
          calc
            g u / (W₀ : ℝ) ^ 4 ≤ (W₀ : ℝ) ^ 3 / (W₀ : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right (h1.trans (pow_le_pow_left₀ (by positivity) h2 3))
                (by positivity)
            _ = 1 / (W₀ : ℝ) := by field_simp [hWp.ne']
        _ = 1 := by
          have hWp : (0 : ℝ) < W₀ := by exact_mod_cast (show 0 < W₀ by omega)
          simp [Nat.card_Icc, hWp.ne']
    have hsplit_e : ∑ u ∈ Icc 1 R,
        (if (u : ℝ) ≤ (β : ℝ) * R then 16 / (u : ℝ) ^ 2 + g u / (4 * ((R : ℝ) + 1) ^ 4) else 0) =
        (∑ u ∈ Icc 1 R, if (u : ℝ) ≤ (β : ℝ) * R then 16 / (u : ℝ) ^ 2 else 0) +
        (∑ u ∈ Icc 1 R, if (u : ℝ) ≤ (β : ℝ) * R then g u / (4 * ((R : ℝ) + 1) ^ 4) else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    linarith [hE1, hE2, hE3, hsplit_e]
  -- Compare truncated main sum with full Icc W₀ R main sum
  have hmain_diff : |(∑ u ∈ Icc 1 R, (if (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u then main u else 0)) -
      ((β : ℝ) ^ 4 / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4| ≤ 1 + Real.log (1 / (β : ℝ)) := by
    have heq1 : ∑ u ∈ Icc 1 R, (if (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u then main u else 0) =
        ∑ u ∈ (Icc W₀ R).filter (fun u : ℕ ↦ (u : ℝ) ≤ (β : ℝ) * R), main u := by
      rw [← sum_filter]
      congr 1; ext u; simp only [mem_filter, mem_Icc]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨h3.2, h2⟩, h3.1⟩
      · exact ⟨⟨hW₀.trans h1, h2⟩, ⟨h3, h1⟩⟩
    have heq2 : ((β : ℝ) ^ 4 / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4 =
        ∑ u ∈ Icc W₀ R, main u := by
      rw [mul_sum]
    have hsplit := sum_filter_add_sum_filter_not (s := Icc W₀ R)
      (fun u : ℕ ↦ (u : ℝ) ≤ (β : ℝ) * R) main
    rw [heq1, heq2, show (∑ u ∈ (Icc W₀ R).filter (fun u : ℕ ↦ (u : ℝ) ≤ (β : ℝ) * R), main u) -
        ∑ u ∈ Icc W₀ R, main u =
        - ∑ u ∈ (Icc W₀ R).filter (fun u : ℕ ↦ ¬ (u : ℝ) ≤ (β : ℝ) * R), main u by linarith,
      abs_neg]
    have hnn : 0 ≤ ∑ u ∈ (Icc W₀ R).filter (fun u : ℕ ↦ ¬ (u : ℝ) ≤ (β : ℝ) * R), main u :=
      sum_nonneg fun u hu ↦ by
        have h1 := (hg u (hW₀.trans (mem_Icc.mp (mem_filter.mp hu).1).1)).1
        dsimp [main]; exact mul_nonneg (div_nonneg (pow_nonneg hβr0.le 4) (by norm_num))
          (div_nonneg h1 (by positivity))
    rw [abs_of_nonneg hnn]
    have hsub : (Icc W₀ R).filter (fun u : ℕ ↦ ¬ (u : ℝ) ≤ (β : ℝ) * R) ⊆
        (Icc 1 R).filter (fun u : ℕ ↦ (β : ℝ) * R < u) := fun u hu ↦ by
      obtain ⟨h1, h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hW₀.trans (mem_Icc.mp h1).1, (mem_Icc.mp h1).2⟩, not_le.mp h2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ by
      have h1 := (hg u (mem_Icc.mp (mem_filter.mp hu).1).1).1
      dsimp [main]; exact mul_nonneg (div_nonneg (pow_nonneg hβr0.le 4) (by norm_num))
        (div_nonneg h1 (by positivity))).trans ?_
    refine (sum_le_sum fun u hu ↦ ?_).trans (sum_inv_band_le' hβr0 hβr1 (by omega))
    have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hup : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have h2 := (hg u hu1).2
    have hβ4 : (β : ℝ) ^ 4 ≤ 1 := pow_le_one₀ hβr0.le hβr1
    dsimp [main]
    calc
      (β : ℝ) ^ 4 / 4 * (g u / (u : ℝ) ^ 4) ≤ 1 * ((u : ℝ) ^ 3 / (u : ℝ) ^ 4) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_right h2 (by positivity))
          (div_nonneg (hg u hu1).1 (by positivity)) (by norm_num)
      _ = 1 / (u : ℝ) := by field_simp [hup.ne']
  have htri := abs_sub_le (∑ u ∈ Icc 1 R, g u * ∑ w ∈ Wf u, (1 : ℝ) / (w : ℝ) ^ 5)
    (∑ u ∈ Icc 1 R, (if (u : ℝ) ≤ (β : ℝ) * R ∧ W₀ ≤ u then main u else 0))
    (((β : ℝ) ^ 4 / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4)
  linarith [htri, hsum_err, hmain_diff]

theorem slice_weighted_shift {g : ℕ → ℝ} {α β : ℚ} {W₀ : ℕ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (hW₀ : 1 ≤ W₀)
    (hg : ∀ u : ℕ, 1 ≤ u → 0 ≤ g u ∧ g u ≤ (u : ℝ) ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, W₀ ≤ R →
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice α β w, g u / (w : ℝ) ^ 3) -
       (((β : ℝ) ^ 4 - (α : ℝ) ^ 4) / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4| ≤ C := by
  by_cases hα0 : α = 0
  · subst hα0
    simpa using slice_zero_weighted_shift (by linarith) hβ hW₀ hg
  · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hβp : 0 < β := hαp.trans hαβ
    obtain ⟨C1, hC1, h1⟩ := slice_zero_weighted_shift hβp hβ hW₀ hg
    obtain ⟨C2, hC2, h2⟩ := slice_zero_weighted_shift hαp (hαβ.le.trans hβ) hW₀ hg
    refine ⟨C1 + C2, by linarith, ?_⟩
    intro R hR
    have hdiff (w : ℕ) : ∑ u ∈ slice α β w, g u / (w : ℝ) ^ 3 =
        (∑ u ∈ slice 0 β w, g u / (w : ℝ) ^ 3) - (∑ u ∈ slice 0 α w, g u / (w : ℝ) ^ 3) := by
      have hsub : slice 0 α w ⊆ slice 0 β w := fun u hu ↦ by
        obtain ⟨hm, hlo, hhi⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hm, hlo, hhi.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hαβ.le) (Nat.cast_nonneg w))⟩
      have hsd : slice β w = slice β w := rfl
      have hsdiff : slice 0 β w \ slice 0 α w = slice α β w := by
        ext u
        simp only [mem_sdiff, slice, Rat.cast_zero, zero_mul, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hm, _, hhi⟩, hnot⟩
          have : (α : ℝ) * w < u := by
            by_contra hle; exact hnot ⟨hm, by exact_mod_cast (show 0 < u by omega), not_lt.mp hle⟩
          exact ⟨hm, this, hhi⟩
        · rintro ⟨hm, hlo, hhi⟩
          exact ⟨⟨hm, by exact_mod_cast (show 0 < u by omega), hhi⟩, fun h ↦ hlo.not_ge h.2.2⟩
      rw [← hsdiff]
      have hadd := sum_sdiff hsub (f := fun u ↦ g u / (w : ℝ) ^ 3)
      linarith
    have heq : (∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice α β w, g u / (w : ℝ) ^ 3) -
        (((β : ℝ) ^ 4 - (α : ℝ) ^ 4) / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4 =
        ((∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice 0 β w, g u / (w : ℝ) ^ 3) -
          ((β : ℝ) ^ 4 / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4) -
        ((∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice 0 α w, g u / (w : ℝ) ^ 3) -
          ((α : ℝ) ^ 4 / 4) * ∑ u ∈ Icc W₀ R, g u / (u : ℝ) ^ 4) := by
      simp_rw [hdiff, mul_sub, sum_sub_distrib]; ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add (h1 R hR) (h2 R hR))

/-! ## Section 3: Closed-form 3-piece Laurent kernel `F(v)` and convexity of `H_y(d)` -/

def vZero : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ))

theorem vZero_pos : 0 < vZero := Real.rpow_pos_of_pos (by norm_num) _

theorem vZero_cube : vZero ^ 3 = 1 / 3 := by
  unfold vZero
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem vZero_ge : (69336 / 100000 : ℝ) ≤ vZero := by
  apply (pow_le_pow_iff_left₀ (by norm_num) vZero_pos.le (by decide : 3 ≠ 0)).mp
  rw [vZero_cube]
  norm_num

theorem exists_bTwo :
    ∃ b₂ : ℝ, 12924 / 10000 ≤ b₂ ∧ b₂ ≤ 12925 / 10000 ∧
      2 * b₂ ^ (-3 : ℤ) + 2 * b₂ ^ (-9 : ℤ) = 9 / 8 := by
  let f (b : ℝ) : ℝ := 2 * b ^ (-3 : ℤ) + 2 * b ^ (-9 : ℤ)
  have hcont : ContinuousOn f (Set.Icc (12924 / 10000 : ℝ) (12925 / 10000)) := by
    intro x hx
    have hne : x ≠ 0 := by linarith [hx.1]
    exact (((continuousAt_const.mul (continuousAt_zpow₀ x (-3) (Or.inl hne))).add
      (continuousAt_const.mul (continuousAt_zpow₀ x (-9) (Or.inl hne))))).continuousWithinAt
  have hlo : 9 / 8 ≤ f (12924 / 10000) := by dsimp [f]; norm_num
  have hhi : f (12925 / 10000) ≤ 9 / 8 := by dsimp [f]; norm_num
  obtain ⟨b₂, hb₂_mem, hb₂_eq⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨hhi, hlo⟩
  exact ⟨b₂, hb₂_mem.1, hb₂_mem.2, hb₂_eq⟩

def bTwo : ℝ := Classical.choose exists_bTwo

theorem bTwo_lo : (12924 / 10000 : ℝ) ≤ bTwo := (Classical.choose_spec exists_bTwo).1
theorem bTwo_hi : bTwo ≤ (12925 / 10000 : ℝ) := (Classical.choose_spec exists_bTwo).2.1
theorem bTwo_pos : 0 < bTwo := by linarith [bTwo_lo]
theorem bTwo_eq : 2 * bTwo ^ (-3 : ℤ) + 2 * bTwo ^ (-9 : ℤ) = 9 / 8 :=
  (Classical.choose_spec exists_bTwo).2.2

theorem vZero_lt_bTwo : vZero < bTwo := by
  have h1 : vZero < 1 := by
    apply (pow_lt_pow_iff_left₀ vZero_pos.le (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [vZero_cube]; norm_num
  linarith [bTwo_lo]

def Kstar : ℝ :=
  9 / 112 * vZero + 9 / 8 * bTwo + bTwo ^ (-2 : ℤ) + bTwo ^ (-8 : ℤ) / 4

theorem Kstar_ge : (21403 / 10000 : ℝ) ≤ Kstar := by
  unfold Kstar
  have h1 : (1 / (12925 / 10000 : ℝ) ^ 2) ≤ bTwo ^ (-2 : ℤ) := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
      show (1 / (12925 / 10000 : ℝ) ^ 2) = ((12925 / 10000 : ℝ) ^ 2)⁻¹ by ring]
    exact inv_anti₀ (pow_pos bTwo_pos 2) (pow_le_pow_left₀ bTwo_pos.le bTwo_hi 2)
  have h2 : (1 / (12925 / 10000 : ℝ) ^ 8) ≤ bTwo ^ (-8 : ℤ) := by
    rw [zpow_neg, show (8 : ℤ) = (8 : ℕ) by rfl, zpow_natCast,
      show (1 / (12925 / 10000 : ℝ) ^ 8) = ((12925 / 10000 : ℝ) ^ 8)⁻¹ by ring]
    exact inv_anti₀ (pow_pos bTwo_pos 8) (pow_le_pow_left₀ bTwo_pos.le bTwo_hi 8)
  linarith [vZero_ge, bTwo_lo, h1, h2]

def Fkern (v : ℝ) : ℝ :=
  if v ≤ vZero then 5 / 4 * v - 3 / 16 * v ^ 4 + 9 / 56 * v ^ 7
  else if v ≤ bTwo then 9 / 112 * vZero + 9 / 8 * v
  else Kstar - v ^ (-2 : ℤ) - v ^ (-8 : ℤ) / 4

def Fkern' (v : ℝ) : ℝ :=
  if v ≤ vZero then 5 / 4 - 3 / 4 * v ^ 3 + 9 / 8 * v ^ 6
  else if v ≤ bTwo then 9 / 8
  else 2 * v ^ (-3 : ℤ) + 2 * v ^ (-9 : ℤ)

theorem Fkern_p1_join :
    5 / 4 * vZero - 3 / 16 * vZero ^ 4 + 9 / 56 * vZero ^ 7 = 9 / 112 * vZero + 9 / 8 * vZero := by
  have h3 := vZero_cube
  have h4 : vZero ^ 4 = vZero / 3 := by rw [show vZero ^ 4 = vZero ^ 3 * vZero by ring, h3]; ring
  have h7 : vZero ^ 7 = vZero / 9 := by rw [show vZero ^ 7 = (vZero ^ 3) ^ 2 * vZero by ring, h3]; ring
  rw [h4, h7]; ring

theorem Fkern_p2_join :
    9 / 112 * vZero + 9 / 8 * bTwo = Kstar - bTwo ^ (-2 : ℤ) - bTwo ^ (-8 : ℤ) / 4 := by
  unfold Kstar; ring

theorem Fkern'_p1_join :
    5 / 4 - 3 / 4 * vZero ^ 3 + 9 / 8 * vZero ^ 6 = 9 / 8 := by
  have h3 := vZero_cube
  have h6 : vZero ^ 6 = 1 / 9 := by rw [show vZero ^ 6 = (vZero ^ 3) ^ 2 by ring, h3]; norm_num
  rw [h3, h6]; norm_num

theorem Fkern'_nonneg_le {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Fkern' v ∧ Fkern' v ≤ 5 / 4 := by
  unfold Fkern'
  split_ifs with h1 h2
  · have hu : v ^ 3 ≤ 1 / 3 := by
      rw [← vZero_cube]; exact pow_le_pow_left₀ hv h1 3
    have hu0 : 0 ≤ v ^ 3 := by positivity
    rw [show v ^ 6 = (v ^ 3) ^ 2 by ring]
    constructor <;> nlinarith [sq_nonneg (v ^ 3 - 1 / 3)]
  · norm_num
  · have hvp : 0 < v := by linarith [bTwo_pos]
    have hinv3 : v ^ (-3 : ℤ) ≤ bTwo ^ (-3 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos bTwo_pos 3) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp h2).le 3)
    have hinv9 : v ^ (-9 : ℤ) ≤ bTwo ^ (-9 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (9 : ℤ) = (9 : ℕ) by rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos bTwo_pos 9) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp h2).le 9)
    constructor
    · positivity
    · linarith [bTwo_eq, hinv3, hinv9]

theorem Fkern'_antitone : AntitoneOn Fkern' (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold Fkern'
  by_cases hx1 : x ≤ vZero
  · have hfx : 5 / 4 - 3 / 4 * x ^ 3 + 9 / 8 * x ^ 6 ≥ 9 / 8 := by
      have hu : x ^ 3 ≤ 1 / 3 := by rw [← vZero_cube]; exact pow_le_pow_left₀ hx0 hx1 3
      rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]
      nlinarith [sq_nonneg (x ^ 3 - 1 / 3)]
    rw [ite_eq_left hx1]
    by_cases hy1 : y ≤ vZero
    · rw [ite_eq_left hy1]
      have hux : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx0 hxy 3
      have huy : y ^ 3 ≤ 1 / 3 := by rw [← vZero_cube]; exact pow_le_pow_left₀ hy0 hy1 3
      rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, show y ^ 6 = (y ^ 3) ^ 2 by ring]
      nlinarith
    · rw [ite_eq_right hy1]
      by_cases hy2 : y ≤ bTwo
      · rw [ite_eq_left hy2]; exact hfx
      · rw [ite_eq_right hy2]
        have h1 : y ^ (-3 : ℤ) ≤ bTwo ^ (-3 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos bTwo_pos 3) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp hy2).le 3)
        have h2 : y ^ (-9 : ℤ) ≤ bTwo ^ (-9 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (9 : ℤ) = (9 : ℕ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos bTwo_pos 9) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp hy2).le 9)
        linarith [bTwo_eq, hfx, h1, h2]
  · have hy1 : ¬ y ≤ vZero := fun h ↦ hx1 (hxy.trans h)
    rw [ite_eq_right hx1, ite_eq_right hy1]
    by_cases hx2 : x ≤ bTwo
    · rw [ite_eq_left hx2]
      by_cases hy2 : y ≤ bTwo
      · rw [ite_eq_left hy2]
      · rw [ite_eq_right hy2]
        have h1 : y ^ (-3 : ℤ) ≤ bTwo ^ (-3 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos bTwo_pos 3) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp hy2).le 3)
        have h2 : y ^ (-9 : ℤ) ≤ bTwo ^ (-9 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (9 : ℤ) = (9 : ℕ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos bTwo_pos 9) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp hy2).le 9)
        linarith [bTwo_eq, h1, h2]
    · have hy2 : ¬ y ≤ bTwo := fun h ↦ hx2 (hxy.trans h)
      have hxp : 0 < x := by linarith [bTwo_pos]
      rw [ite_eq_right hx2, ite_eq_right hy2]
      have h1 : y ^ (-3 : ℤ) ≤ x ^ (-3 : ℤ) := by
        rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hxp 3) (pow_le_pow_left₀ hxp.le hxy 3)
      have h2 : y ^ (-9 : ℤ) ≤ x ^ (-9 : ℤ) := by
        rw [zpow_neg, zpow_neg, show (9 : ℤ) = (9 : ℕ) by rfl, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hxp 9) (pow_le_pow_left₀ hxp.le hxy 9)
      linarith

private theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d x : ℝ}
    (h1 : HasDerivWithinAt f d (Set.Iic x) x) (h2 : HasDerivWithinAt f d (Set.Ici x) x) :
    HasDerivAt f d x := by
  have hu : HasDerivWithinAt f d (Set.Iic x ∪ Set.Ici x) x := h1.union h2
  rw [Set.Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

theorem bTwo_cube_gt_one : 1 < bTwo ^ 3 :=
  one_lt_pow₀ (by linarith [bTwo_lo] : (1 : ℝ) < bTwo) (by decide : 3 ≠ 0)

private theorem hasDerivAt_Fkern_pos {v : ℝ} (hv : 0 < v) : HasDerivAt Fkern (Fkern' v) v := by
  let g1 (x : ℝ) := 5 / 4 * x - 3 / 16 * x ^ 4 + 9 / 56 * x ^ 7
  let g2 (x : ℝ) := 9 / 112 * vZero + 9 / 8 * x
  let g3 (x : ℝ) := Kstar - x ^ (-2 : ℤ) - x ^ (-8 : ℤ) / 4
  have hg1 (x : ℝ) : HasDerivAt g1 (5 / 4 - 3 / 4 * x ^ 3 + 9 / 8 * x ^ 6) x := by
    have h := (((hasDerivAt_id x).const_mul (5 / 4 : ℝ)).sub
      ((hasDerivAt_pow 4 x).const_mul (3 / 16 : ℝ))).add
      ((hasDerivAt_pow 7 x).const_mul (9 / 56 : ℝ))
    have hf : (((fun y : ℝ ↦ (5 / 4 : ℝ) * id y) - fun y ↦ (3 / 16 : ℝ) * y ^ 4) +
        fun y ↦ (9 / 56 : ℝ) * y ^ 7) = g1 := by funext y; dsimp [g1]
    rw [hf] at h
    convert h using 1; ring
  have hg2 (x : ℝ) : HasDerivAt g2 (9 / 8) x := by
    have h := (hasDerivAt_const x (9 / 112 * vZero)).add ((hasDerivAt_id x).const_mul (9 / 8 : ℝ))
    have hf : ((fun _ : ℝ ↦ 9 / 112 * vZero) + fun y ↦ (9 / 8 : ℝ) * id y) = g2 := by
      funext y; dsimp [g2]
    rw [hf] at h
    convert h using 1; norm_num
  have hg3 {x : ℝ} (hx : x ≠ 0) : HasDerivAt g3 (2 * x ^ (-3 : ℤ) + 2 * x ^ (-9 : ℤ)) x := by
    have h := ((hasDerivAt_const x Kstar).sub (hasDerivAt_zpow (-2) x (Or.inl hx))).sub
      ((hasDerivAt_zpow (-8) x (Or.inl hx)).div_const 4)
    have hf : (((fun _ : ℝ ↦ Kstar) - fun y ↦ y ^ (-2 : ℤ)) - fun y ↦ y ^ (-8 : ℤ) / 4) = g3 := by
      funext y; dsimp [g3]
    rw [hf] at h
    convert h using 1
    push_cast
    ring
  by_cases h1 : v < vZero
  · rw [show Fkern' v = 5 / 4 - 3 / 4 * v ^ 3 + 9 / 8 * v ^ 6 by simp [Fkern', h1.le]]
    refine (hg1 v).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h1] with x hx
    simp [Fkern, hx.le, g1]
  · by_cases he1 : v = vZero
    · subst he1
      rw [show Fkern' vZero = 9 / 8 by simp [Fkern', Fkern'_p1_join]]
      have hleft : HasDerivWithinAt Fkern (9 / 8) (Set.Iic vZero) vZero := by
        have hd := (hg1 vZero).hasDerivWithinAt (s := Set.Iic vZero)
        rw [Fkern'_p1_join] at hd
        exact hd.congr (fun x hx ↦ by simp [Fkern, Set.mem_Iic.mp hx, g1])
          (by simp [Fkern, g1])
      have hright : HasDerivWithinAt Fkern (9 / 8) (Set.Ici vZero) vZero := by
        have hd := (hg2 vZero).hasDerivWithinAt (s := Set.Ici vZero)
        refine hd.congr_of_eventuallyEq_of_mem ?_ (show vZero ∈ Set.Ici vZero by exact le_rfl)
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds vZero_lt_bTwo), self_mem_nhdsWithin] with x hx1 hx2
          by_cases he : x = vZero
          · subst he; simpa [Fkern, g2] using Fkern_p1_join
          · have hgt : vZero < x := lt_of_le_of_ne (Set.mem_Ici.mp hx2) (Ne.symm he)
            simp [Fkern, not_le.mpr hgt, (Set.mem_Iio.mp hx1).le, g2]
      exact hasDerivAt_of_Iic_Ici hleft hright
    · have hgt1 : vZero < v := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm he1)
      by_cases h2 : v < bTwo
      · rw [show Fkern' v = 9 / 8 by simp [Fkern', not_le.mpr hgt1, h2.le]]
        refine (hg2 v).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt1 h2] with x hx
        simp [Fkern, not_le.mpr hx.1, hx.2.le, g2]
      · by_cases he2 : v = bTwo
        · subst he2
          rw [show Fkern' bTwo = 9 / 8 by simp [Fkern', not_le.mpr vZero_lt_bTwo]]
          have hleft : HasDerivWithinAt Fkern (9 / 8) (Set.Iic bTwo) bTwo := by
            have hd := (hg2 bTwo).hasDerivWithinAt (s := Set.Iic bTwo)
            refine hd.congr_of_eventuallyEq_of_mem ?_ (show bTwo ∈ Set.Iic bTwo by exact le_rfl)
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds vZero_lt_bTwo), self_mem_nhdsWithin] with x hx1 hx2
            simp [Fkern, not_le.mpr (Set.mem_Ioi.mp hx1), Set.mem_Iic.mp hx2, g2]
          have hright : HasDerivWithinAt Fkern (9 / 8) (Set.Ici bTwo) bTwo := by
            have hd := (hg3 bTwo_pos.ne').hasDerivWithinAt (s := Set.Ici bTwo)
            rw [bTwo_eq] at hd
            refine hd.congr (fun x hx ↦ ?_) (by
              simp only [Fkern, ite_eq_right (not_le.mpr vZero_lt_bTwo), ite_eq_left (le_refl bTwo)]
              exact Fkern_p2_join)
            by_cases he : x = bTwo
            · subst he
              simp only [Fkern, ite_eq_right (not_le.mpr vZero_lt_bTwo), ite_eq_left (le_refl bTwo)]
              exact Fkern_p2_join
            · have hgt : bTwo < x := lt_of_le_of_ne (Set.mem_Ici.mp hx) (Ne.symm he)
              simp [Fkern, not_le.mpr (vZero_lt_bTwo.trans hgt), not_le.mpr hgt, g3]
          exact hasDerivAt_of_Iic_Ici hleft hright
        · have hgt2 : bTwo < v := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm he2)
          rw [show Fkern' v = 2 * v ^ (-3 : ℤ) + 2 * v ^ (-9 : ℤ) by
            simp [Fkern', not_le.mpr (vZero_lt_bTwo.trans hgt2), not_le.mpr hgt2]]
          refine (hg3 hv.ne').congr_of_eventuallyEq ?_
          filter_upwards [eventually_gt_nhds hgt2] with x hx
          simp [Fkern, not_le.mpr (vZero_lt_bTwo.trans hx), not_le.mpr hx, g3]

/-- Pointwise kernel minorant using our 3-piece Laurent `Fkern'`. -/
theorem kernel_lower_Fkern' {x X d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hX0 : 0 < X) (hXub : X ≤ x ^ 3) (hne : X ≠ d) :
    (1 / d) * Fkern' (x / d ^ (1 / 3 : ℝ)) ≤ 1 / (X + d) + asymP (X - d) := by
  have hd3 : 0 < d ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd _
  have hv_pos : 0 < x / d ^ (1 / 3 : ℝ) := div_pos hx hd3
  set v : ℝ := x / d ^ (1 / 3 : ℝ)
  have hv3 : v ^ 3 = x ^ 3 / d := by
    dsimp [v]; rw [div_pow, ← Real.rpow_mul_natCast hd.le]; norm_num
  have h1 : 1 / (X + d) + asymP (X - d) =
      (1 / d) * (1 / (X / d + 1) + asymP (X / d - 1)) := by
    have hs := asymP_scale (z := X - d) hd
    rw [show (X - d) / d = X / d - 1 by field_simp [hd.ne']] at hs
    have hX1 : 1 / (X / d + 1) = d / (X + d) := by field_simp [hd.ne', (by positivity : X + d ≠ 0)]
    rw [hX1, hs]
    field_simp [hd.ne']
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set t : ℝ := X / d
  have ht0 : 0 < t := div_pos hX0 hd
  have htub : t ≤ v ^ 3 := by rw [hv3]; exact div_le_div_of_nonneg_right hXub hd.le
  have htne : t ≠ 1 := fun he ↦ hne (by have := (div_eq_one_iff_eq hd.ne').mp he; exact this)
  by_cases hlt1 : t < 1
  · have hP : asymP (t - 1) = 1 / (4 * (1 - t)) := by
      unfold asymP; rw [ite_eq_right (by linarith)]; ring
    rw [hP]
    have hcs : 9 / 8 ≤ 1 / (t + 1) + 1 / (4 * (1 - t)) := by
      have : 1 / (t + 1) + 1 / (4 * (1 - t)) - 9 / 8 = (3 * t - 1) ^ 2 / (8 * (1 - t ^ 2)) := by
        field_simp [(by linarith : t + 1 ≠ 0), (by linarith : 1 - t ≠ 0),
          (by nlinarith : 1 - t ^ 2 ≠ 0)]
        ring
      have hnn : 0 ≤ (3 * t - 1) ^ 2 / (8 * (1 - t ^ 2)) := by
        apply div_nonneg (sq_nonneg _); nlinarith
      linarith
    unfold Fkern'
    by_cases hv1 : v ≤ vZero
    · rw [ite_eq_left hv1]
      have htu : t ≤ 1 / 3 := htub.trans (by rw [← vZero_cube]; exact pow_le_pow_left₀ hv_pos.le hv1 3)
      -- 1/(u+1) + 1/(4(1-u)) is decreasing on [0, 1/3]
      have hmono : 1 / (v ^ 3 + 1) + 1 / (4 * (1 - v ^ 3)) ≤ 1 / (t + 1) + 1 / (4 * (1 - t)) := by
        have hv3_le : v ^ 3 ≤ 1 / 3 := by rw [← vZero_cube]; exact pow_le_pow_left₀ hv_pos.le hv1 3
        set u : ℝ := v ^ 3
        have hu_pos : 0 ≤ u := by positivity
        have hdiff : (1 / (t + 1) + 1 / (4 * (1 - t))) - (1 / (u + 1) + 1 / (4 * (1 - u))) =
            (u - t) * (3 - 5 * t - 5 * u + 3 * t * u) /
            (4 * (1 - t ^ 2) * (1 - u ^ 2)) := by
          have hd1 : t + 1 ≠ 0 := by linarith
          have hd2 : 1 - t ≠ 0 := by linarith
          have hd3 : u + 1 ≠ 0 := by linarith
          have hd4 : 1 - u ≠ 0 := by linarith
          have hd5 : 1 - t ^ 2 ≠ 0 := by nlinarith
          have hd6 : 1 - u ^ 2 ≠ 0 := by nlinarith
          field_simp [hd1, hd2, hd3, hd4, hd5, hd6]
          ring
        have hnum : 0 ≤ 3 - 5 * t - 5 * u + 3 * t * u := by
          have hfac : 3 - 5 * t - 5 * u + 3 * t * u =
              3 * (1 / 3 - t) * (1 / 3 - u) + 4 * (1 / 3 - t) + 4 * (1 / 3 - u) := by ring
          rw [hfac]
          nlinarith
        have hnn : 0 ≤ (u - t) * (3 - 5 * t - 5 * u + 3 * t * u) /
            (4 * (1 - t ^ 2) * (1 - u ^ 2)) := by
          apply div_nonneg (mul_nonneg (by linarith) hnum); nlinarith
        linarith
      -- Key quadratic identity at u = v^3
      have hid : 1 / (v ^ 3 + 1) + 1 / (4 * (1 - v ^ 3)) -
          (5 / 4 - 3 / 4 * v ^ 3 + 9 / 8 * v ^ 6) =
          (v ^ 3) ^ 2 * (1 - 3 * v ^ 3) ^ 2 / (8 * (1 - (v ^ 3) ^ 2)) := by
        have hv3_le : v ^ 3 ≤ 1 / 3 := by rw [← vZero_cube]; exact pow_le_pow_left₀ hv_pos.le hv1 3
        set u : ℝ := v ^ 3
        rw [show v ^ 6 = u ^ 2 by dsimp [u]; ring]
        have hd1 : u + 1 ≠ 0 := by linarith [show 0 ≤ u by positivity]
        have hd2 : 1 - u ≠ 0 := by linarith
        have hd3 : 1 - u ^ 2 ≠ 0 := by nlinarith [show 0 ≤ u by positivity]
        field_simp [hd1, hd2, hd3]
        ring
      have hnn : 0 ≤ (v ^ 3) ^ 2 * (1 - 3 * v ^ 3) ^ 2 / (8 * (1 - (v ^ 3) ^ 2)) := by
        have hv3_le : v ^ 3 ≤ 1 / 3 := by rw [← vZero_cube]; exact pow_le_pow_left₀ hv_pos.le hv1 3
        apply div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)); nlinarith
      linarith
    · rw [ite_eq_right hv1]
      by_cases hv2 : v ≤ bTwo
      · rw [ite_eq_left hv2]; exact hcs
      · rw [ite_eq_right hv2]
        have h1 : v ^ (-3 : ℤ) ≤ bTwo ^ (-3 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos bTwo_pos 3) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp hv2).le 3)
        have h2 : v ^ (-9 : ℤ) ≤ bTwo ^ (-9 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (9 : ℤ) = (9 : ℕ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos bTwo_pos 9) (pow_le_pow_left₀ bTwo_pos.le (not_le.mp hv2).le 9)
        linarith [bTwo_eq, hcs, h1, h2]
  · -- t > 1
    have hgt1 : 1 < t := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm htne)
    have hP : asymP (t - 1) = 1 / (t - 1) := by unfold asymP; rw [ite_eq_left (by linarith)]
    rw [hP]
    have hcomb : 1 / (t + 1) + 1 / (t - 1) = 2 * t / (t ^ 2 - 1) := by
      field_simp [(by linarith : t + 1 ≠ 0), (by linarith : t - 1 ≠ 0),
        (by nlinarith : t ^ 2 - 1 ≠ 0)]; ring
    rw [hcomb]
    have hdec : 2 * v ^ 3 / (v ^ 6 - 1) ≤ 2 * t / (t ^ 2 - 1) := by
      have hv3_gt : 1 < v ^ 3 := hgt1.trans_le htub
      set u : ℝ := v ^ 3
      rw [show v ^ 6 = u ^ 2 by dsimp [u]; ring,
        div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      have hfac : 2 * t * (u ^ 2 - 1) - 2 * u * (t ^ 2 - 1) = 2 * (u - t) * (t * u + 1) := by ring
      have hnn : 0 ≤ 2 * (u - t) * (t * u + 1) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have h1v3 : 1 < v ^ 3 := hgt1.trans_le htub
    have hv_gt1 : 1 < v := by
      by_contra hle; have := pow_le_pow_left₀ hv_pos.le (not_lt.mp hle) 3; linarith
    have hv_gt0 : ¬ v ≤ vZero := by
      have : vZero < 1 := by
        apply (pow_lt_pow_iff_left₀ vZero_pos.le (by norm_num) (by decide : 3 ≠ 0)).mp
        rw [vZero_cube]; norm_num
      linarith
    unfold Fkern'
    rw [ite_eq_right hv_gt0]
    by_cases hv2 : v ≤ bTwo
    · rw [ite_eq_left hv2]
      have hmin : 2 * bTwo ^ 3 / (bTwo ^ 6 - 1) ≤ 2 * v ^ 3 / (v ^ 6 - 1) := by
        have hb3 : 1 < bTwo ^ 3 := bTwo_cube_gt_one
        set u : ℝ := v ^ 3
        set w : ℝ := bTwo ^ 3
        have huw : u ≤ w := pow_le_pow_left₀ hv_pos.le hv2 3
        rw [show bTwo ^ 6 = w ^ 2 by dsimp [w]; ring, show v ^ 6 = u ^ 2 by dsimp [u]; ring,
          div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        have hfac : 2 * u * (w ^ 2 - 1) - 2 * w * (u ^ 2 - 1) = 2 * (w - u) * (u * w + 1) := by ring
        have hnn : 0 ≤ 2 * (w - u) * (u * w + 1) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      have hrat_b : (9 / 8 : ℝ) ≤ 2 * bTwo ^ 3 / (bTwo ^ 6 - 1) := by
        have hb3 : 1 < bTwo ^ 3 := bTwo_cube_gt_one
        have hbd : 2 * bTwo ^ (-3 : ℤ) + 2 * bTwo ^ (-9 : ℤ) ≤ 2 * bTwo ^ 3 / (bTwo ^ 6 - 1) := by
          rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, show (9 : ℤ) = (9 : ℕ) by rfl,
            zpow_natCast, zpow_natCast]
          have hden : 0 < bTwo ^ 6 - 1 := by nlinarith [sq_nonneg (bTwo ^ 3 - 1)]
          have hcalc : 2 * bTwo ^ 3 / (bTwo ^ 6 - 1) - (2 * (bTwo ^ 3)⁻¹ + 2 * (bTwo ^ 9)⁻¹) =
              2 / (bTwo ^ 9 * (bTwo ^ 6 - 1)) := by
            field_simp [(pow_pos bTwo_pos 3).ne', (pow_pos bTwo_pos 9).ne', hden.ne']
            ring
          have hnn : 0 ≤ 2 / (bTwo ^ 9 * (bTwo ^ 6 - 1)) :=
            div_nonneg (by norm_num) (mul_pos (pow_pos bTwo_pos 9) hden).le
          linarith
        linarith [bTwo_eq]
      linarith
    · rw [ite_eq_right hv2]
      have hbd : 2 * v ^ (-3 : ℤ) + 2 * v ^ (-9 : ℤ) ≤ 2 * v ^ 3 / (v ^ 6 - 1) := by
        rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, show (9 : ℤ) = (9 : ℕ) by rfl,
          zpow_natCast, zpow_natCast]
        have hden : 0 < v ^ 6 - 1 := by nlinarith [sq_nonneg (v ^ 3 - 1)]
        have hcalc : 2 * v ^ 3 / (v ^ 6 - 1) - (2 * (v ^ 3)⁻¹ + 2 * (v ^ 9)⁻¹) =
            2 / (v ^ 9 * (v ^ 6 - 1)) := by
          field_simp [(pow_pos hv_pos 3).ne', (pow_pos hv_pos 9).ne', hden.ne']
          ring
        have hnn : 0 ≤ 2 / (v ^ 9 * (v ^ 6 - 1)) :=
          div_nonneg (by norm_num) (mul_pos (pow_pos hv_pos 9) hden).le
        linarith
      linarith

/-- Discrete left-Riemann lower bound for `Fkern'` using the mean value theorem. -/
theorem discrete_left_riemann {K₁ v w : ℕ} {d : ℝ}
    (hK : 1 ≤ K₁) (hKv : K₁ ≤ v) (hvw : v ≤ w) (hd : 0 < d) :
    d ^ (-(2 / 3 : ℝ)) * Fkern (((v : ℝ) / w) / d ^ (1 / 3 : ℝ)) - 5 / 4 * ((K₁ : ℝ) / (w * d)) ≤
    (1 / (w : ℝ)) * ∑ u ∈ Ico K₁ v, (1 / d) * Fkern' (((u : ℝ) / w) / d ^ (1 / 3 : ℝ)) := by
  have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hd3 : 0 < d ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd _
  have hstep (u : ℕ) (hu : u ∈ Ico K₁ v) :
      d ^ (-(2 / 3 : ℝ)) * (Fkern (((u + 1 : ℝ) / w) / d ^ (1 / 3 : ℝ)) -
        Fkern (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))) ≤
      (1 / (w : ℝ)) * ((1 / d) * Fkern' (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))) := by
    have hu1 : 1 ≤ u := hK.trans (mem_Ico.mp hu).1
    have ha_pos : 0 < ((u : ℝ) / w) / d ^ (1 / 3 : ℝ) := by
      have : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      positivity
    have hab : ((u : ℝ) / w) / d ^ (1 / 3 : ℝ) < (((u : ℝ) + 1) / w) / d ^ (1 / 3 : ℝ) := by
      apply div_lt_div_of_pos_right _ hd3
      exact div_lt_div_of_pos_right (by linarith) hwp
    have hcont : ContinuousOn Fkern (Set.Icc (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))
        ((((u : ℝ) + 1) / w) / d ^ (1 / 3 : ℝ))) := fun t ht ↦
      (hasDerivAt_Fkern_pos (ha_pos.trans_le ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))
        ((((u : ℝ) + 1) / w) / d ^ (1 / 3 : ℝ)), HasDerivAt Fkern (Fkern' t) t := fun t ht ↦
      hasDerivAt_Fkern_pos (ha_pos.trans ht.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Fkern Fkern' hab hcont hdiff
    -- Above line avoids needing deriv = Fkern' manually
    have hanti := Fkern'_antitone ha_pos.le (ha_pos.trans hc.1).le hc.1.le
    have hdt : (((u : ℝ) + 1) / w) / d ^ (1 / 3 : ℝ) - ((u : ℝ) / w) / d ^ (1 / 3 : ℝ) =
        1 / ((w : ℝ) * d ^ (1 / 3 : ℝ)) := by
      field_simp [hwp.ne', hd3.ne']; ring
    have hmul_eq : Fkern (((u + 1 : ℝ) / w) / d ^ (1 / 3 : ℝ)) -
        Fkern (((u : ℝ) / w) / d ^ (1 / 3 : ℝ)) =
        Fkern' c * (1 / ((w : ℝ) * d ^ (1 / 3 : ℝ))) := by
      have hne : (((u : ℝ) + 1) / w) / d ^ (1 / 3 : ℝ) - ((u : ℝ) / w) / d ^ (1 / 3 : ℝ) ≠ 0 := by
        linarith
      rw [← hdt, hslope, div_mul_cancel₀ _ hne]
    rw [hmul_eq]
    have hd_pow : d ^ (-(2 / 3 : ℝ)) * (1 / d ^ (1 / 3 : ℝ)) = 1 / d := by
      rw [one_div, ← Real.rpow_neg hd.le, ← Real.rpow_add hd,
        show (-(2 / 3 : ℝ) + -(1 / 3 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, one_div]
    calc
      d ^ (-(2 / 3 : ℝ)) * (Fkern' c * (1 / ((w : ℝ) * d ^ (1 / 3 : ℝ))))
          = (1 / (w : ℝ)) * ((d ^ (-(2 / 3 : ℝ)) * (1 / d ^ (1 / 3 : ℝ))) * Fkern' c) := by ring
      _ = (1 / (w : ℝ)) * ((1 / d) * Fkern' c) := by rw [hd_pow]
      _ ≤ (1 / (w : ℝ)) * ((1 / d) * Fkern' (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hanti (by positivity)) (by positivity)
  have htele (n : ℕ) (hn : K₁ ≤ n) :
      ∑ u ∈ Ico K₁ n, (Fkern (((u + 1 : ℝ) / w) / d ^ (1 / 3 : ℝ)) -
        Fkern (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))) =
      Fkern (((n : ℝ) / w) / d ^ (1 / 3 : ℝ)) - Fkern (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ)) := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases he : K₁ = m + 1
      · subst he; simp
      · rw [show Ico K₁ (m + 1) = insert m (Ico K₁ m) by
          ext x; simp only [mem_Ico, mem_insert]; omega]
        rw [sum_insert (by simp), ih (by omega)]
        push_cast; ring
  have hF_ub : Fkern (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ)) ≤
      5 / 4 * (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ)) := by
    set t := ((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ)
    have htp : 0 < t := by
      have : (0 : ℝ) < K₁ := by exact_mod_cast (show 0 < K₁ by omega)
      positivity
    have hF0 : Fkern 0 = 0 := by simp [Fkern, vZero_pos.le]
    -- Apply MVT on [0, t] (splitting or direct since F is continuous at 0)
    have hcont : ContinuousOn Fkern (Set.Icc 0 t) := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        have heq : Fkern =ᶠ[nhdsWithin 0 (Set.Icc 0 t)]
            (fun x ↦ 5 / 4 * x - 3 / 16 * x ^ 4 + 9 / 56 * x ^ 7) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds vZero_pos)] with x hx
          simp [Fkern, (Set.mem_Iio.mp hx).le]
        have hc0 : ContinuousWithinAt (fun x : ℝ ↦ 5 / 4 * x - 3 / 16 * x ^ 4 + 9 / 56 * x ^ 7)
            (Set.Icc 0 t) 0 := by fun_prop
        exact hc0.congr_of_eventuallyEq heq (by simp [Fkern, vZero_pos.le])
      · exact (hasDerivAt_Fkern_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0))).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt Fkern (Fkern' s) s := fun s hs ↦
      hasDerivAt_Fkern_pos hs.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Fkern Fkern' htp hcont hdiff
    rw [hF0, sub_zero, sub_zero] at hslope
    have hle := (Fkern'_nonneg_le hc.1.le).2
    have : Fkern t = Fkern' c * t := by rw [hslope, div_mul_cancel₀ _ htp.ne']
    nlinarith
  have hd_pow : d ^ (-(2 / 3 : ℝ)) * (1 / d ^ (1 / 3 : ℝ)) = 1 / d := by
    rw [one_div, ← Real.rpow_neg hd.le, ← Real.rpow_add hd,
      show (-(2 / 3 : ℝ) + -(1 / 3 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, one_div]
  have hK_err : d ^ (-(2 / 3 : ℝ)) * Fkern (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ)) ≤
      5 / 4 * ((K₁ : ℝ) / (w * d)) := by
    calc
      d ^ (-(2 / 3 : ℝ)) * Fkern (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ))
          ≤ d ^ (-(2 / 3 : ℝ)) * (5 / 4 * (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hF_ub (by positivity)
      _ = 5 / 4 * ((K₁ : ℝ) / w) * (d ^ (-(2 / 3 : ℝ)) * (1 / d ^ (1 / 3 : ℝ))) := by ring
      _ = 5 / 4 * ((K₁ : ℝ) / (w * d)) := by rw [hd_pow]; ring
  calc
    d ^ (-(2 / 3 : ℝ)) * Fkern (((v : ℝ) / w) / d ^ (1 / 3 : ℝ)) - 5 / 4 * ((K₁ : ℝ) / (w * d))
        ≤ d ^ (-(2 / 3 : ℝ)) * (Fkern (((v : ℝ) / w) / d ^ (1 / 3 : ℝ)) -
            Fkern (((K₁ : ℝ) / w) / d ^ (1 / 3 : ℝ))) := by linarith
    _ = ∑ u ∈ Ico K₁ v, d ^ (-(2 / 3 : ℝ)) * (Fkern (((u + 1 : ℝ) / w) / d ^ (1 / 3 : ℝ)) -
          Fkern (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))) := by rw [← mul_sum, htele v hKv]
    _ ≤ ∑ u ∈ Ico K₁ v, (1 / (w : ℝ)) * ((1 / d) * Fkern' (((u : ℝ) / w) / d ^ (1 / 3 : ℝ))) :=
          sum_le_sum hstep
    _ = (1 / (w : ℝ)) * ∑ u ∈ Ico K₁ v, (1 / d) * Fkern' (((u : ℝ) / w) / d ^ (1 / 3 : ℝ)) := by
          rw [← mul_sum]

/-- `H_y(d) = d^(-2/3) * Fkern(y / d^(1/3))` and its convexity tangent inequality. -/
def Hy (y d : ℝ) : ℝ := d ^ (-(2 / 3 : ℝ)) * Fkern (y / d ^ (1 / 3 : ℝ))

def Hy' (y d : ℝ) : ℝ :=
  if 3 * y ^ 3 ≤ d then
    -(5 / 4) * y * d ^ (-2 : ℤ) + 3 / 8 * y ^ 4 * d ^ (-3 : ℤ) - 27 / 56 * y ^ 7 * d ^ (-4 : ℤ)
  else if y ^ 3 ≤ bTwo ^ 3 * d then
    -(1 / 168) * 9 * vZero * d ^ (-(5 / 3 : ℝ)) - 9 / 8 * y * d ^ (-2 : ℤ)
  else
    -(2 / 3) * Kstar * d ^ (-(5 / 3 : ℝ)) - d / (2 * y ^ 8)

theorem Hy_mono_y {y₁ y₂ d : ℝ} (hy1 : 0 < y₁) (h12 : y₁ ≤ y₂) (hd : 0 < d) :
    Hy y₁ d ≤ Hy y₂ d := by
  unfold Hy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hd3 : 0 < d ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd _
  have hle : y₁ / d ^ (1 / 3 : ℝ) ≤ y₂ / d ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_right h12 hd3.le
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq]
  · have hpos : 0 < y₁ / d ^ (1 / 3 : ℝ) := div_pos hy1 hd3
    have hcont : ContinuousOn Fkern (Set.Icc (y₁ / d ^ (1 / 3 : ℝ)) (y₂ / d ^ (1 / 3 : ℝ))) :=
      fun t ht ↦ (hasDerivAt_Fkern_pos (hpos.trans_le ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (y₁ / d ^ (1 / 3 : ℝ)) (y₂ / d ^ (1 / 3 : ℝ)),
        HasDerivAt Fkern (Fkern' t) t := fun t ht ↦
      hasDerivAt_Fkern_pos (hpos.trans ht.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Fkern Fkern' hlt hcont hdiff
    have hnn := (Fkern'_nonneg_le (hpos.trans hc.1).le).1
    have hne : y₂ / d ^ (1 / 3 : ℝ) - y₁ / d ^ (1 / 3 : ℝ) ≠ 0 := by linarith
    have heq : Fkern (y₂ / d ^ (1 / 3 : ℝ)) - Fkern (y₁ / d ^ (1 / 3 : ℝ)) =
        Fkern' c * (y₂ / d ^ (1 / 3 : ℝ) - y₁ / d ^ (1 / 3 : ℝ)) := by
      rw [hslope, div_mul_cancel₀ _ hne]
    nlinarith

theorem Hy_eq_pieces {y d : ℝ} (hy : 0 < y) (hd : 0 < d) :
    Hy y d =
      if 3 * y ^ 3 ≤ d then
        5 / 4 * y * d ^ (-1 : ℤ) - 3 / 16 * y ^ 4 * d ^ (-2 : ℤ) + 9 / 56 * y ^ 7 * d ^ (-3 : ℤ)
      else if y ^ 3 ≤ bTwo ^ 3 * d then
        9 / 112 * vZero * d ^ (-(2 / 3 : ℝ)) + 9 / 8 * y * d ^ (-1 : ℤ)
      else
        Kstar * d ^ (-(2 / 3 : ℝ)) - y ^ (-2 : ℤ) - d ^ 2 / (4 * y ^ 8) := by
  have hd3 : 0 < d ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd _
  have hiff1 : y / d ^ (1 / 3 : ℝ) ≤ vZero ↔ 3 * y ^ 3 ≤ d := by
    rw [← pow_le_pow_iff_left₀ (by positivity) vZero_pos.le (by decide : 3 ≠ 0),
      vZero_cube, div_pow, ← Real.rpow_mul_natCast hd.le]
    norm_num
    rw [div_le_div_iff₀ hd (by norm_num)]
    constructor <;> intro h <;> linarith
  have hiff2 : y / d ^ (1 / 3 : ℝ) ≤ bTwo ↔ y ^ 3 ≤ bTwo ^ 3 * d := by
    rw [← pow_le_pow_iff_left₀ (by positivity) bTwo_pos.le (by decide : 3 ≠ 0),
      div_pow, ← Real.rpow_mul_natCast hd.le]
    norm_num
    exact div_le_iff₀ hd
  have hdp1 : d ^ (-(2 / 3 : ℝ)) / d ^ (1 / 3 : ℝ) = d ^ (-1 : ℤ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hd.le, ← Real.rpow_add hd, zpow_neg_one,
      show (-(2 / 3 : ℝ) + -(1 / 3 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hdp4 : d ^ (-(2 / 3 : ℝ)) / (d ^ (1 / 3 : ℝ)) ^ 4 = d ^ (-2 : ℤ) := by
    rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast d 2, ← Real.rpow_neg hd.le]
    norm_num
  have hdp7 : d ^ (-(2 / 3 : ℝ)) / (d ^ (1 / 3 : ℝ)) ^ 7 = d ^ (-3 : ℤ) := by
    rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast d 3, ← Real.rpow_neg hd.le]
    norm_num
  have hdp2 : d ^ (-(2 / 3 : ℝ)) * (d ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]; norm_num
  have hdp8 : d ^ (-(2 / 3 : ℝ)) * (d ^ (1 / 3 : ℝ)) ^ 8 = d ^ 2 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd,
      show (-(2 / 3 : ℝ) + 1 / 3 * (8 : ℕ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold Hy Fkern
  by_cases h1 : 3 * y ^ 3 ≤ d
  · rw [ite_eq_left (hiff1.mpr h1), ite_eq_left h1]
    rw [show d ^ (-(2 / 3 : ℝ)) * (5 / 4 * (y / d ^ (1 / 3 : ℝ)) -
        3 / 16 * (y / d ^ (1 / 3 : ℝ)) ^ 4 + 9 / 56 * (y / d ^ (1 / 3 : ℝ)) ^ 7) =
        5 / 4 * y * (d ^ (-(2 / 3 : ℝ)) / d ^ (1 / 3 : ℝ)) -
        3 / 16 * y ^ 4 * (d ^ (-(2 / 3 : ℝ)) / (d ^ (1 / 3 : ℝ)) ^ 4) +
        9 / 56 * y ^ 7 * (d ^ (-(2 / 3 : ℝ)) / (d ^ (1 / 3 : ℝ)) ^ 7) by ring]
    rw [hdp1, hdp4, hdp7]
  · rw [ite_eq_right (mt hiff1.mp h1), ite_eq_right h1]
    by_cases h2 : y ^ 3 ≤ bTwo ^ 3 * d
    · rw [ite_eq_left (hiff2.mpr h2), ite_eq_left h2]
      rw [show d ^ (-(2 / 3 : ℝ)) * (9 / 112 * vZero + 9 / 8 * (y / d ^ (1 / 3 : ℝ))) =
          9 / 112 * vZero * d ^ (-(2 / 3 : ℝ)) +
          9 / 8 * y * (d ^ (-(2 / 3 : ℝ)) / d ^ (1 / 3 : ℝ)) by ring, hdp1]
    · rw [ite_eq_right (mt hiff2.mp h2), ite_eq_right h2]
      have hz2 : (y / d ^ (1 / 3 : ℝ)) ^ (-2 : ℤ) = y ^ (-2 : ℤ) * (d ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast,
          div_pow, inv_div]
        field_simp [hy.ne']
      have hz8 : (y / d ^ (1 / 3 : ℝ)) ^ (-8 : ℤ) = (d ^ (1 / 3 : ℝ)) ^ 8 / y ^ 8 := by
        rw [zpow_neg, show (8 : ℤ) = (8 : ℕ) by rfl, zpow_natCast, div_pow, inv_div]
      rw [hz2, hz8]
      calc
        d ^ (-(2 / 3 : ℝ)) * (Kstar - y ^ (-2 : ℤ) * (d ^ (1 / 3 : ℝ)) ^ 2 -
            (d ^ (1 / 3 : ℝ)) ^ 8 / y ^ 8 / 4)
            = Kstar * d ^ (-(2 / 3 : ℝ)) - y ^ (-2 : ℤ) * (d ^ (-(2 / 3 : ℝ)) * (d ^ (1 / 3 : ℝ)) ^ 2) -
              (d ^ (-(2 / 3 : ℝ)) * (d ^ (1 / 3 : ℝ)) ^ 8) / (4 * y ^ 8) := by ring
        _ = Kstar * d ^ (-(2 / 3 : ℝ)) - y ^ (-2 : ℤ) - d ^ 2 / (4 * y ^ 8) := by
              rw [hdp2, hdp8, mul_one]

theorem Hy_convex_tangent {y d d₀ : ℝ} (hy : 0 < y) (hd : 0 < d) (hd₀ : 0 < d₀) :
    Hy y d₀ + Hy' y d₀ * (d - d₀) ≤ Hy y d := by
  let g1 (t : ℝ) := 5 / 4 * y * t ^ (-1 : ℤ) - 3 / 16 * y ^ 4 * t ^ (-2 : ℤ) +
    9 / 56 * y ^ 7 * t ^ (-3 : ℤ)
  let g1' (t : ℝ) := -(5 / 4) * y * t ^ (-2 : ℤ) + 3 / 8 * y ^ 4 * t ^ (-3 : ℤ) -
    27 / 56 * y ^ 7 * t ^ (-4 : ℤ)
  let g2 (t : ℝ) := 9 / 112 * vZero * t ^ (-(2 / 3 : ℝ)) + 9 / 8 * y * t ^ (-1 : ℤ)
  let g2' (t : ℝ) := -(1 / 168) * 9 * vZero * t ^ (-(5 / 3 : ℝ)) - 9 / 8 * y * t ^ (-2 : ℤ)
  let g3 (t : ℝ) := Kstar * t ^ (-(2 / 3 : ℝ)) - y ^ (-2 : ℤ) - t ^ 2 / (4 * y ^ 8)
  let g3' (t : ℝ) := -(2 / 3) * Kstar * t ^ (-(5 / 3 : ℝ)) - t / (2 * y ^ 8)
  have hg1d {t : ℝ} (ht : 0 < t) : HasDerivAt g1 (g1' t) t := by
    have h := (((hasDerivAt_zpow (-1) t (Or.inl ht.ne')).const_mul (5 / 4 * y)).sub
      ((hasDerivAt_zpow (-2) t (Or.inl ht.ne')).const_mul (3 / 16 * y ^ 4))).add
      ((hasDerivAt_zpow (-3) t (Or.inl ht.ne')).const_mul (9 / 56 * y ^ 7))
    convert h using 1; dsimp [g1']; push_cast; ring
  have hg2d {t : ℝ} (ht : 0 < t) : HasDerivAt g2 (g2' t) t := by
    have h := ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := -(2 / 3 : ℝ))).const_mul (9 / 112 * vZero)).add
      ((hasDerivAt_zpow (-1) t (Or.inl ht.ne')).const_mul (9 / 8 * y))
    have hf : ((fun s : ℝ ↦ (9 / 112 * vZero) * s ^ (-(2 / 3 : ℝ))) +
        fun s : ℝ ↦ (9 / 8 * y) * s ^ (-1 : ℤ)) = g2 := by funext s; dsimp [g2]
    rw [hf] at h
    convert h using 1; dsimp [g2']; norm_num; ring
  have hg3d {t : ℝ} (ht : 0 < t) : HasDerivAt g3 (g3' t) t := by
    have h := (((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := -(2 / 3 : ℝ))).const_mul Kstar).sub
      (hasDerivAt_const t (y ^ (-2 : ℤ)))).sub ((hasDerivAt_pow 2 t).div_const (4 * y ^ 8))
    have hf : (((fun s : ℝ ↦ Kstar * s ^ (-(2 / 3 : ℝ))) - fun _ : ℝ ↦ y ^ (-2 : ℤ)) -
        fun s : ℝ ↦ s ^ 2 / (4 * y ^ 8)) = g3 := by funext s; dsimp [g3]
    rw [hf] at h
    convert h using 1; dsimp [g3']; norm_num; ring
  -- Join equalities at t₁ = 3 y^3 and t₂ = (y / bTwo)^3
  let t₁ := 3 * y ^ 3
  let t₂ := y ^ 3 / bTwo ^ 3
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; exact div_pos (pow_pos hy 3) (pow_pos bTwo_pos 3)
  have ht₂_lt_t₁ : t₂ < t₁ := by
    dsimp [t₁, t₂]
    rw [div_lt_iff₀ (pow_pos bTwo_pos 3)]
    have hb3 := bTwo_cube_gt_one
    nlinarith [pow_pos hy 3]
  have hjoin1' : g1' t₁ = g2' t₁ := by
    dsimp [g1', g2', t₁]
    have hpow : (3 * y ^ 3) ^ (-(5 / 3 : ℝ)) = vZero⁻¹ * y ^ (-5 : ℤ) / 9 := by
      have h1 : (3 * y ^ 3) ^ (-(5 / 3 : ℝ)) = (3 : ℝ) ^ (-(5 / 3 : ℝ)) * (y ^ 3) ^ (-(5 / 3 : ℝ)) :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h2 : (y ^ 3) ^ (-(5 / 3 : ℝ)) = y ^ (-5 : ℤ) := by
        rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy.le,
          show ((3 : ℕ) : ℝ) * -(5 / 3 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      have h3 : (3 : ℝ) ^ (-(5 / 3 : ℝ)) = vZero⁻¹ / 9 := by
        unfold vZero
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          show (3 : ℝ) ^ (- -(1 / 3 : ℝ)) / 9 = (3 : ℝ) ^ (- -(1 / 3 : ℝ)) * (9 : ℝ)⁻¹ by ring,
          show (9 : ℝ)⁻¹ = (3 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          show (-(5 / 3 : ℝ)) = (-(-(1 / 3 : ℝ)) + (-2 : ℝ)) by norm_num]
      rw [h1, h2, h3]; ring
    rw [hpow, zpow_neg, zpow_neg, zpow_neg, zpow_neg]
    have hmul1 : vZero * vZero⁻¹ = 1 := mul_inv_cancel₀ vZero_pos.ne'
    field_simp [hy.ne', vZero_pos.ne']
    norm_num
  have hjoin2' : g2' t₂ = g3' t₂ := by
    dsimp [g2', g3', t₂]
    have hpow : (y ^ 3 / bTwo ^ 3) ^ (-(5 / 3 : ℝ)) = bTwo ^ 5 * y ^ (-5 : ℤ) := by
      rw [Real.div_rpow (pow_pos hy 3).le (pow_pos bTwo_pos 3).le,
        ← Real.rpow_natCast y 3, ← Real.rpow_natCast bTwo 3,
        ← Real.rpow_mul hy.le, ← Real.rpow_mul bTwo_pos.le,
        show ((3 : ℕ) : ℝ) * -(5 / 3 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        Real.rpow_intCast, div_eq_mul_inv,
        show bTwo ^ (-5 : ℤ) = (bTwo ^ 5)⁻¹ by rw [zpow_neg]; norm_cast,
        inv_inv, mul_comm]
    rw [hpow]
    have hb := bTwo_eq
    rw [show bTwo ^ (-3 : ℤ) = (bTwo ^ 3)⁻¹ by rw [zpow_neg]; norm_cast,
        show bTwo ^ (-9 : ℤ) = (bTwo ^ 9)⁻¹ by rw [zpow_neg]; norm_cast] at hb
    unfold Kstar
    rw [show bTwo ^ (-2 : ℤ) = (bTwo ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
        show bTwo ^ (-8 : ℤ) = (bTwo ^ 8)⁻¹ by rw [zpow_neg]; norm_cast]
    have h5 : (y ^ 3 / bTwo ^ 3) ^ (-2 : ℤ) = bTwo ^ 6 / y ^ 6 := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, div_pow, inv_div]
      ring
    rw [h5, zpow_neg, show (5 : ℤ) = (5 : ℕ) by rfl, zpow_natCast]
    have hb_poly : 2 * bTwo ^ 6 + 2 = 9 / 8 * bTwo ^ 9 := by
      have hpos : bTwo ^ 9 ≠ 0 := (pow_pos bTwo_pos 9).ne'
      have h1 : (2 * (bTwo ^ 3)⁻¹ + 2 * (bTwo ^ 9)⁻¹) * bTwo ^ 9 = 9 / 8 * bTwo ^ 9 := by rw [hb]
      have h2 : (2 * (bTwo ^ 3)⁻¹ + 2 * (bTwo ^ 9)⁻¹) * bTwo ^ 9 = 2 * bTwo ^ 6 + 2 := by
        field_simp [bTwo_pos.ne', (pow_pos bTwo_pos 3).ne', hpos]
      linarith
    field_simp [hy.ne', bTwo_pos.ne']
    nlinarith [hb_poly, pow_pos bTwo_pos 6]
  -- Each g_i' is monotone on its piece
  have hg1'_mono : MonotoneOn g1' (Set.Ici t₁) := by
    have hd1 : ∀ t ∈ Set.Ioi t₁, 0 ≤ deriv g1' t := by
      intro t ht
      have htp : 0 < t := ht₁_pos.trans ht
      have hda : HasDerivAt g1' (5 / 2 * y * t ^ (-3 : ℤ) - 9 / 8 * y ^ 4 * t ^ (-4 : ℤ) +
          27 / 14 * y ^ 7 * t ^ (-5 : ℤ)) t := by
        have h := (((hasDerivAt_zpow (-2) t (Or.inl htp.ne')).const_mul (-(5 / 4) * y)).add
          ((hasDerivAt_zpow (-3) t (Or.inl htp.ne')).const_mul (3 / 8 * y ^ 4))).sub
          ((hasDerivAt_zpow (-4) t (Or.inl htp.ne')).const_mul (27 / 56 * y ^ 7))
        convert h using 1; norm_num; ring
      rw [hda.deriv]
      set u := y ^ 3 / t
      have hu : 0 < u ∧ u ≤ 1 / 3 := ⟨by positivity, by
        rw [div_le_div_iff₀ htp (by norm_num)]; linarith [Set.mem_Ioi.mp ht]⟩
      have heq : 5 / 2 * y * t ^ (-3 : ℤ) - 9 / 8 * y ^ 4 * t ^ (-4 : ℤ) +
          27 / 14 * y ^ 7 * t ^ (-5 : ℤ) =
          (y / t ^ 3) * (5 / 2 - 9 / 8 * u + 27 / 14 * u ^ 2) := by
        dsimp [u]; rw [zpow_neg, zpow_neg, zpow_neg]; field_simp [htp.ne']
      rw [heq]
      exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (u - 9 / 16)])
    exact monotoneOn_of_deriv_nonneg (convex_Ici t₁)
      (fun t ht ↦ by
        have htp : t ≠ 0 := (ht₁_pos.trans_le ht).ne'
        dsimp [g1']
        exact ((((continuousAt_const.mul (continuousAt_zpow₀ t (-2) (Or.inl htp))).add
          (continuousAt_const.mul (continuousAt_zpow₀ t (-3) (Or.inl htp)))).sub
          (continuousAt_const.mul (continuousAt_zpow₀ t (-4) (Or.inl htp))))).continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have htp : t ≠ 0 := (ht₁_pos.trans ht).ne'
        dsimp [g1']
        exact ((((hasDerivAt_zpow (-2) t (Or.inl htp)).const_mul _).add
          ((hasDerivAt_zpow (-3) t (Or.inl htp)).const_mul _)).sub
          ((hasDerivAt_zpow (-4) t (Or.inl htp)).const_mul _)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact hd1 t ht)
  have hg2'_mono : MonotoneOn g2' (Set.Icc t₂ t₁) := by
    intro a ha b hb hab
    have hap : 0 < a := ht₂_pos.trans_le ha.1
    dsimp [g2']
    have h1 : b ^ (-(5 / 3 : ℝ)) ≤ a ^ (-(5 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hap hab (by norm_num)
    have h2 : b ^ (-2 : ℤ) ≤ a ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hap 2) (pow_le_pow_left₀ hap.le hab 2)
    nlinarith [vZero_pos, hy]
  have hg3'_mono : MonotoneOn g3' (Set.Ioo 0 t₂) := by
    have hd3 : ∀ t ∈ Set.Ioo 0 t₂, 0 ≤ deriv g3' t := by
      intro t ht
      have htp : 0 < t := ht.1
      have hda : HasDerivAt g3' ((10 / 9) * Kstar * t ^ (-(8 / 3 : ℝ)) - 1 / (2 * y ^ 8)) t := by
        have h := ((Real.hasDerivAt_rpow_const (Or.inl htp.ne') (p := -(5 / 3 : ℝ))).const_mul (-(2 / 3) * Kstar)).sub
          ((hasDerivAt_id t).div_const (2 * y ^ 8))
        have hf : ((fun s : ℝ ↦ (-(2 / 3) * Kstar) * s ^ (-(5 / 3 : ℝ))) -
            fun s : ℝ ↦ id s / (2 * y ^ 8)) = g3' := by funext s; dsimp [g3']
        rw [hf] at h
        convert h using 1; norm_num; ring
      rw [hda.deriv]
      have ht_le : t ≤ y ^ 3 := by
        have hb3 : 1 < bTwo ^ 3 := bTwo_cube_gt_one
        have : t < y ^ 3 / bTwo ^ 3 := ht.2
        rw [lt_div_iff₀ (pow_pos bTwo_pos 3)] at this
        nlinarith [pow_pos hy 3]
      have hpow : y ^ (-8 : ℤ) ≤ t ^ (-(8 / 3 : ℝ)) := by
        calc
          y ^ (-8 : ℤ) = (y ^ 3) ^ (-(8 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy.le,
              show ((3 : ℕ) : ℝ) * -(8 / 3 : ℝ) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          _ ≤ t ^ (-(8 / 3 : ℝ)) := Real.rpow_le_rpow_of_nonpos htp ht_le (by norm_num)
      have hK := Kstar_ge
      rw [zpow_neg, show (8 : ℤ) = (8 : ℕ) by rfl, zpow_natCast] at hpow
      have h1 : (10 / 9 : ℝ) * Kstar * (y ^ 8)⁻¹ ≤ (10 / 9) * Kstar * t ^ (-(8 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by linarith)
      have h2 : 1 / (2 * y ^ 8) ≤ (10 / 9 : ℝ) * Kstar * (y ^ 8)⁻¹ := by
        rw [show 1 / (2 * y ^ 8) = (1 / 2) * (y ^ 8)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact monotoneOn_of_deriv_nonneg (convex_Ioo 0 t₂)
      (fun t ht ↦ by
        dsimp [g3']
        exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht.1.ne'))).sub
          (continuousAt_id.div_const _)).continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioo] at ht
        dsimp [g3']
        exact (((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := -(5 / 3 : ℝ))).const_mul _).sub
          ((hasDerivAt_id t).div_const _)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ioo] at ht; exact hd3 t ht)
  -- Global monotonicity of Hy' y on (0, ∞)
  have hHy'_mono : MonotoneOn (Hy' y) (Set.Ioi 0) := by
    have heq_p1 {t : ℝ} (ht : t₁ ≤ t) : Hy' y t = g1' t := by simp [Hy', g1', t₁, ht]
    have heq_p2 {t : ℝ} (h1 : t < t₁) (h2 : t₂ ≤ t) : Hy' y t = g2' t := by
      have hb : y ^ 3 ≤ bTwo ^ 3 * t := by
        dsimp [t₂] at h2; rw [div_le_iff₀ (pow_pos bTwo_pos 3)] at h2; linarith
      dsimp [Hy', g2', t₁] at h1 ⊢
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left hb]
    have heq_p3 {t : ℝ} (h2 : t < t₂) : Hy' y t = g3' t := by
      have h1 : t < t₁ := h2.trans ht₂_lt_t₁
      have hnb : ¬ y ^ 3 ≤ bTwo ^ 3 * t := by
        dsimp [t₂] at h2; rw [lt_div_iff₀ (pow_pos bTwo_pos 3)] at h2; linarith
      dsimp [Hy', g3', t₁] at h1 ⊢
      rw [ite_eq_right (not_le.mpr h1), ite_eq_right hnb]
    have hg3_le_t2 {t : ℝ} (ht : 0 < t) (h2 : t < t₂) : g3' t ≤ g3' t₂ := by
      -- continuity of g3' at t₂
      have hcont : ContinuousAt g3' t₂ := by
        dsimp [g3']
        exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht₂_pos.ne'))).sub
          (continuousAt_id.div_const _)
      have hlim : Filter.Tendsto g3' (nhdsWithin t₂ (Set.Iio t₂)) (nhds (g3' t₂)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hlim
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h2), self_mem_nhdsWithin] with s hs1 hs2
      exact hg3'_mono ⟨ht, h2⟩ ⟨ht.trans hs1, hs2⟩ hs1.le
    intro a ha b hb hab
    by_cases ha1 : t₁ ≤ a
    · rw [heq_p1 ha1, heq_p1 (ha1.trans hab)]; exact hg1'_mono ha1 (ha1.trans hab) hab
    · by_cases ha2 : t₂ ≤ a
      · rw [heq_p2 (not_le.mp ha1) ha2]
        by_cases hb1 : t₁ ≤ b
        · rw [heq_p1 hb1]
          exact (hg2'_mono ⟨ha2, (not_le.mp ha1).le⟩ ⟨ht₂_lt_t₁.le, le_rfl⟩ (not_le.mp ha1).le).trans
            (hjoin1'.symm.le.trans (hg1'_mono le_rfl hb1 hb1))
        · rw [heq_p2 (not_le.mp hb1) (ha2.trans hab)]
          exact hg2'_mono ⟨ha2, (not_le.mp ha1).le⟩ ⟨ha2.trans hab, (not_le.mp hb1).le⟩ hab
      · rw [heq_p3 (not_le.mp ha2)]
        by_cases hb2 : b < t₂
        · rw [heq_p3 hb2]; exact hg3'_mono ⟨ha, not_le.mp ha2⟩ ⟨hb, hb2⟩ hab
        · have hstep1 := (hg3_le_t2 ha (not_le.mp ha2)).trans hjoin2'.symm.le
          by_cases hb1 : t₁ ≤ b
          · rw [heq_p1 hb1]
            exact hstep1.trans ((hg2'_mono ⟨le_rfl, ht₂_lt_t₁.le⟩ ⟨ht₂_lt_t₁.le, le_rfl⟩ ht₂_lt_t₁.le).trans
              (hjoin1'.symm.le.trans (hg1'_mono le_rfl hb1 hb1)))
          · rw [heq_p2 (not_le.mp hb1) (not_lt.mp hb2)]
            exact hstep1.trans (hg2'_mono ⟨le_rfl, ht₂_lt_t₁.le⟩ ⟨not_lt.mp hb2, (not_le.mp hb1).le⟩ (not_lt.mp hb2))
  -- Global HasDerivAt (Hy y) (Hy' y t) t on (0, ∞)
  have hHy_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt (Hy y) (Hy' y t) t := by
    have heq_f : ∀ s > 0, Hy y s =
        if t₁ ≤ s then g1 s else if t₂ ≤ s then g2 s else g3 s := by
      intro s hs
      rw [Hy_eq_pieces hy hs]
      have : y ^ 3 ≤ bTwo ^ 3 * s ↔ t₂ ≤ s := by
        dsimp [t₂]
        rw [div_le_iff₀ (pow_pos bTwo_pos 3), mul_comm]
      simp [t₁, g1, g2, g3, this]
    have hjoin1 : g1 t₁ = g2 t₁ := by
      dsimp [g1, g2, t₁]
      have hp : (3 * y ^ 3) ^ (-(2 / 3 : ℝ)) = vZero ^ 2 * y ^ (-2 : ℤ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast y 3, ← Real.rpow_mul hy.le,
          show ((3 : ℕ) : ℝ) * -(2 / 3 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        have : (3 : ℝ) ^ (-(2 / 3 : ℝ)) = vZero ^ 2 := by
          unfold vZero; rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        rw [this]
      rw [hp, show y ^ (-2 : ℤ) = (y ^ 2)⁻¹ by rw [zpow_neg]; norm_cast, zpow_neg, zpow_neg, zpow_neg]
      have hv3 := vZero_cube
      rw [show 9 / 112 * vZero * (vZero ^ 2 * (y ^ 2)⁻¹) = 9 / 112 * vZero ^ 3 * (y ^ 2)⁻¹ by ring, hv3]
      field_simp [hy.ne']
      ring
    have hjoin2 : g2 t₂ = g3 t₂ := by
      dsimp [g2, g3, t₂]
      have hp : (y ^ 3 / bTwo ^ 3) ^ (-(2 / 3 : ℝ)) = bTwo ^ 2 * y ^ (-2 : ℤ) := by
        rw [Real.div_rpow (pow_pos hy 3).le (pow_pos bTwo_pos 3).le,
          ← Real.rpow_natCast y 3, ← Real.rpow_natCast bTwo 3,
          ← Real.rpow_mul hy.le, ← Real.rpow_mul bTwo_pos.le,
          show ((3 : ℕ) : ℝ) * -(2 / 3 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          Real.rpow_intCast, div_eq_mul_inv,
          show bTwo ^ (-2 : ℤ) = (bTwo ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
          inv_inv, mul_comm]
      rw [hp]
      unfold Kstar
      rw [show y ^ (-2 : ℤ) = (y ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
          show bTwo ^ (-2 : ℤ) = (bTwo ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
          show bTwo ^ (-8 : ℤ) = (bTwo ^ 8)⁻¹ by rw [zpow_neg]; norm_cast]
      field_simp [hy.ne', bTwo_pos.ne']
      ring
    by_cases h1 : t₁ < t
    · rw [show Hy' y t = g1' t by simp [Hy', g1', t₁, h1.le]]
      refine (hg1d ht).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h1] with s hs
      rw [heq_f s (ht₁_pos.trans hs), ite_eq_left hs.le]
    · by_cases he1 : t = t₁
      · subst he1
        rw [show Hy' y t₁ = g1' t₁ by simp [Hy', g1', t₁]]
        have hleft : HasDerivWithinAt (Hy y) (g1' t₁) (Set.Iic t₁) t₁ := by
          rw [hjoin1']
          have hd := (hg2d ht₁_pos).hasDerivWithinAt (s := Set.Iic t₁)
          refine hd.congr_of_eventuallyEq_of_mem ?_ (show t₁ ∈ Set.Iic t₁ by exact le_rfl)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₂_lt_t₁), self_mem_nhdsWithin] with s hs1 hs2
          rw [heq_f s (ht₂_pos.trans hs1)]
          by_cases he : s = t₁
          · subst he; simpa using hjoin1
          · have hlt_s : s < t₁ := lt_of_le_of_ne (Set.mem_Iic.mp hs2) he
            rw [ite_eq_right (not_le.mpr hlt_s), ite_eq_left (Set.mem_Ioi.mp hs1).le]
        have hright : HasDerivWithinAt (Hy y) (g1' t₁) (Set.Ici t₁) t₁ := by
          have hd := (hg1d ht₁_pos).hasDerivWithinAt (s := Set.Ici t₁)
          exact hd.congr (fun s hs ↦ by rw [heq_f s (ht₁_pos.trans_le hs), ite_eq_left (Set.mem_Ici.mp hs)])
            (by rw [heq_f t₁ ht₁_pos, ite_eq_left le_rfl])
        exact hasDerivAt_of_Iic_Ici hleft hright
      · have hlt1 : t < t₁ := lt_of_le_of_ne (not_lt.mp h1) he1
        by_cases h2 : t₂ < t
        · rw [show Hy' y t = g2' t by
            have hb : y ^ 3 ≤ bTwo ^ 3 * t := by
              dsimp [t₂] at h2; rw [div_lt_iff₀ (pow_pos bTwo_pos 3)] at h2; linarith
            dsimp [Hy', g2', t₁] at hlt1 ⊢
            rw [ite_eq_right (not_le.mpr hlt1), ite_eq_left hb]]
          refine (hg2d ht).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds h2 hlt1] with s hs
          rw [heq_f s (ht₂_pos.trans hs.1), ite_eq_right (not_le.mpr hs.2), ite_eq_left hs.1.le]
        · by_cases he2 : t = t₂
          · subst he2
            rw [show Hy' y t₂ = g2' t₂ by
              have hb : y ^ 3 ≤ bTwo ^ 3 * t₂ := by
                dsimp [t₂]; rw [mul_div_cancel₀ _ (pow_pos bTwo_pos 3).ne']
              dsimp [Hy', g2', t₁] at ht₂_lt_t₁ ⊢
              rw [ite_eq_right (not_le.mpr ht₂_lt_t₁), ite_eq_left hb]]
            have hleft : HasDerivWithinAt (Hy y) (g2' t₂) (Set.Iic t₂) t₂ := by
              rw [hjoin2']
              have hd := (hg3d ht₂_pos).hasDerivWithinAt (s := Set.Iic t₂)
              refine hd.congr_of_eventuallyEq_of_mem ?_ (show t₂ ∈ Set.Iic t₂ by exact le_rfl)
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₂_pos), self_mem_nhdsWithin] with s hs1 hs2
              rw [heq_f s (Set.mem_Ioi.mp hs1)]
              by_cases he : s = t₂
              · subst he; rw [ite_eq_right (not_le.mpr ht₂_lt_t₁), ite_eq_left le_rfl]; exact hjoin2
              · have hlt2 : s < t₂ := lt_of_le_of_ne (Set.mem_Iic.mp hs2) he
                rw [ite_eq_right (not_le.mpr (hlt2.trans ht₂_lt_t₁)), ite_eq_right (not_le.mpr hlt2)]
            have hright : HasDerivWithinAt (Hy y) (g2' t₂) (Set.Ici t₂) t₂ := by
              have hd := (hg2d ht₂_pos).hasDerivWithinAt (s := Set.Ici t₂)
              refine hd.congr_of_eventuallyEq_of_mem ?_ (show t₂ ∈ Set.Ici t₂ by exact le_rfl)
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₂_lt_t₁), self_mem_nhdsWithin] with s hs1 hs2
              rw [heq_f s (ht₂_pos.trans_le (Set.mem_Ici.mp hs2)),
                ite_eq_right (not_le.mpr (Set.mem_Iio.mp hs1)),
                ite_eq_left (Set.mem_Ici.mp hs2)]
            exact hasDerivAt_of_Iic_Ici hleft hright
          · have hlt2 : t < t₂ := lt_of_le_of_ne (not_lt.mp h2) he2
            rw [show Hy' y t = g3' t by
              have hnb : ¬ y ^ 3 ≤ bTwo ^ 3 * t := by
                dsimp [t₂] at hlt2; rw [lt_div_iff₀ (pow_pos bTwo_pos 3)] at hlt2; linarith
              dsimp [Hy', g3', t₁] at hlt1 ⊢
              rw [ite_eq_right (not_le.mpr hlt1), ite_eq_right hnb]]
            refine (hg3d ht).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds ht hlt2] with s hs
            rw [heq_f s hs.1, ite_eq_right (not_le.mpr (hs.2.trans ht₂_lt_t₁)),
              ite_eq_right (not_le.mpr hs.2)]
  -- Conclude by MVT between d₀ and d
  rcases lt_trichotomy d d₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn (Hy y) (Set.Icc d d₀) := fun s hs ↦
      (hHy_deriv (hd.trans_le hs.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo d d₀, HasDerivAt (Hy y) (Hy' y s) s := fun s hs ↦
      hHy_deriv (hd.trans hs.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Hy y) (Hy' y) hlt hcont hdiff
    have hmono := hHy'_mono (hd.trans hc.1) hd₀ hc.2.le
    have hne : d₀ - d ≠ 0 := by linarith
    have heq : Hy y d₀ - Hy y d = Hy' y c * (d₀ - d) := by rw [hslope, div_mul_cancel₀ _ hne]
    nlinarith
  · simp
  · have hcont : ContinuousOn (Hy y) (Set.Icc d₀ d) := fun s hs ↦
      (hHy_deriv (hd₀.trans_le hs.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo d₀ d, HasDerivAt (Hy y) (Hy' y s) s := fun s hs ↦
      hHy_deriv (hd₀.trans hs.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Hy y) (Hy' y) hgt hcont hdiff
    have hmono := hHy'_mono hd₀ (hd₀.trans hc.1) hc.1.le
    have hne : d - d₀ ≠ 0 := by linarith
    have heq : Hy y d - Hy y d₀ = Hy' y c * (d - d₀) := by rw [hslope, div_mul_cancel₀ _ hne]
    nlinarith

/-- Soundness of the cell tangent inequality `P(z)` when `H ≤ 1`. -/
theorem asymP_minorant_low {X Y Z s H q : ℝ}
    (_hX0 : 0 ≤ X) (_hY0 : 0 ≤ Y) (hZ0 : 0 < Z) (hZ1 : Z ≤ 1)
    (hXs : X + Y ≤ s) (hsH : s ≤ H) (hH1 : H ≤ 1) (hq : 0 < q)
    (hne : X + Y - Z ≠ 0) :
    q + q ^ 2 * (X + Y - Z) - (1 - Z) * max 0 (2 * q ^ 2 * H - q) ≤ asymP (X + Y - Z) := by
  set z := X + Y - Z
  set e := 1 - Z
  set f := s - X - Y
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hse : z ≤ s * e := by nlinarith
  by_cases hneg : z < 0
  · have hP : asymP z = 1 / (4 * (-z)) := by unfold asymP; rw [ite_eq_right (by linarith)]
    rw [hP]
    have htan : q + q ^ 2 * z ≤ 1 / (4 * (-z)) := by
      have : 1 / (4 * (-z)) - (q + q ^ 2 * z) = (1 + 2 * q * z) ^ 2 / (4 * (-z)) := by
        field_simp [(by linarith : -z ≠ 0)]; ring
      have hnn : 0 ≤ (1 + 2 * q * z) ^ 2 / (4 * (-z)) := by
        apply div_nonneg (sq_nonneg _); linarith
      linarith
    have hcorr : 0 ≤ e * max 0 (2 * q ^ 2 * H - q) :=
      mul_nonneg he0 (le_max_left 0 _)
    linarith
  · have hpos : 0 < z := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hne)
    have hP : asymP z = 1 / z := by unfold asymP; rw [ite_eq_left hpos]
    rw [hP]
    have htan : 2 * q - q ^ 2 * z ≤ 1 / z := by
      have : 1 / z - (2 * q - q ^ 2 * z) = (1 - q * z) ^ 2 / z := by
        field_simp [hpos.ne']; ring
      have hnn : 0 ≤ (1 - q * z) ^ 2 / z := div_nonneg (sq_nonneg _) hpos.le
      linarith
    have h1 : 2 * q ^ 2 * z - q ≤ e * max 0 (2 * q ^ 2 * H - q) := by
      by_cases hc : 2 * q ^ 2 * H - q ≤ 0
      · have hzH : z ≤ H := by nlinarith
        have : 2 * q ^ 2 * z - q ≤ 0 := by nlinarith
        linarith [mul_nonneg he0 (le_max_left 0 (2 * q ^ 2 * H - q))]
      · have hpos_c : 0 < 2 * q ^ 2 * H - q := not_le.mp hc
        have : z ≤ H * e := hse.trans (mul_le_mul_of_nonneg_right hsH he0)
        have h2 : 2 * q ^ 2 * z - q ≤ e * (2 * q ^ 2 * H - q) := by nlinarith
        have h3 : max 0 (2 * q ^ 2 * H - q) = 2 * q ^ 2 * H - q := max_eq_right hpos_c.le
        rw [h3]; exact h2
    linarith

/-- Soundness of the cell tangent inequality `P(z)` when `L > 1` (using `f / L` factor). -/
theorem asymP_minorant_high {X Y Z s L q : ℝ}
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 < Z) (hZ1 : Z ≤ 1)
    (hXs : X + Y ≤ s) (hLs : L ≤ s) (hL1 : 1 < L) (hq : 0 < q)
    (hne : X + Y - Z ≠ 0) :
    2 * q - q ^ 2 * (X + Y - Z) -
      ((s - X - Y) / L) * max (q * L / (L - 1)) (q + 2 * q ^ 2) ≤ asymP (X + Y - Z) := by
  set z := X + Y - Z
  set e := 1 - Z
  set f := s - X - Y
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  set M := max (q * L / (L - 1)) (q + 2 * q ^ 2)
  have hM_nn : 0 ≤ M := (le_max_right _ _).trans' (by positivity)
  by_cases hpos : 0 < z
  · have hP : asymP z = 1 / z := by unfold asymP; rw [ite_eq_left hpos]
    rw [hP]
    have htan : 2 * q - q ^ 2 * z ≤ 1 / z := by
      have : 1 / z - (2 * q - q ^ 2 * z) = (1 - q * z) ^ 2 / z := by
        field_simp [hpos.ne']; ring
      have hnn : 0 ≤ (1 - q * z) ^ 2 / z := div_nonneg (sq_nonneg _) hpos.le
      linarith
    have : 0 ≤ (f / L) * M := mul_nonneg (div_nonneg hf0 hL0.le) hM_nn
    linarith
  · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    have hP : asymP z = 1 / (4 * (-z)) := by unfold asymP; rw [ite_eq_right (by linarith)]
    rw [hP]
    have htan : q + q ^ 2 * z ≤ 1 / (4 * (-z)) := by
      have : 1 / (4 * (-z)) - (q + q ^ 2 * z) = (1 + 2 * q * z) ^ 2 / (4 * (-z)) := by
        field_simp [(by linarith : -z ≠ 0)]; ring
      have hnn : 0 ≤ (1 + 2 * q * z) ^ 2 / (4 * (-z)) := by
        apply div_nonneg (sq_nonneg _); linarith
      linarith
    -- Check (2q - q^2 z) - (q + q^2 z) = q - 2 q^2 z ≤ q + 2 q^2 (f - s + 1) ≤ (f / s) * M
    have hf_ge : s - 1 ≤ f := by linarith
    have hneed : q - 2 * q ^ 2 * z ≤ q + 2 * q ^ 2 * (f - s + 1) := by nlinarith
    have hs_ge : s - 1 > 0 := by linarith
    have hM1 : q * s / (s - 1) ≤ M := by
      have : q * s / (s - 1) ≤ q * L / (L - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact this.trans (le_max_left _ _)
    have hM2 : q + 2 * q ^ 2 ≤ M := le_max_right _ _
    have hlin : q + 2 * q ^ 2 * (f - s + 1) ≤ (f / s) * M := by
      have hfs : f ≤ s := by linarith
      have hlo : q ≤ ((s - 1) / s) * M := by
        have : q * s / (s - 1) ≤ M := hM1
        rw [div_le_iff₀ (by linarith)] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
        linarith
      have hhi : q + 2 * q ^ 2 ≤ (s / s) * M := by rw [div_self hs0.ne', one_mul]; exact hM2
      have h1 : (s - f) * q ≤ (s - f) * (((s - 1) / s) * M) :=
        mul_le_mul_of_nonneg_left hlo (by linarith)
      have h2 : (f - s + 1) * (q + 2 * q ^ 2) ≤ (f - s + 1) * ((s / s) * M) :=
        mul_le_mul_of_nonneg_left hhi (by linarith)
      have hsum : (s - f) * q + (f - s + 1) * (q + 2 * q ^ 2) =
          q + 2 * q ^ 2 * (f - s + 1) := by ring
      have hrhs : (s - f) * (((s - 1) / s) * M) + (f - s + 1) * ((s / s) * M) =
          (f / s) * M := by field_simp [hs0.ne']; ring
      linarith
    have hdiv : f / s ≤ f / L := div_le_div_of_nonneg_left hf0 hL0 hLs
    linarith [mul_le_mul_of_nonneg_right hdiv hM_nn]


end Erdos41
