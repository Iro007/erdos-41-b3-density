module

public import Erdos41.Capacity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! Compactness reformulation of the original question. A single finite horizon
must defeat all initial segments for a prescribed positive density. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Set Filter

def tally (A : Set ℕ) (N : ℕ) : ℕ := (A ∩ Icc 1 N).ncard

def ratio (A : Set ℕ) (N : ℕ) : ℝ := tally A N / (N : ℝ) ^ (1/3 : ℝ)

/-- A candidate for the search up to B. The extra one makes the initial
cutoffs harmless and disappears in the lower limit. -/
def Feasible (k B : ℕ) (S : Finset ℕ) : Prop :=
  (S : Set ℕ) ⊆ Icc 1 B ∧ NtupleCondition (S : Set ℕ) 3 ∧
    ∀ N ≤ B, N ≤ (k * (tally S N + 1))^3

def FiniteObstruction : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ S : Finset ℕ, ¬ Feasible k B S

theorem NtupleCondition.subset {A B : Set ℕ} {n : ℕ} (h : NtupleCondition A n)
    (hs : B ⊆ A) : NtupleCondition B n := fun I J hi hj ↦
  h I J (fun i hI ↦ hs (hi i hI)) (fun j hJ ↦ hs (hj j hJ))

private theorem tally_eq {A B : Set ℕ} {N : ℕ}
    (h : ∀ i ∈ Icc 1 N, i ∈ A ↔ i ∈ B) : tally A N = tally B N := by
  have he : A ∩ Icc 1 N = B ∩ Icc 1 N := by
    ext i
    exact ⟨fun ⟨ha,hi⟩ ↦ ⟨(h i hi).mp ha,hi⟩, fun ⟨hb,hi⟩ ↦ ⟨(h i hi).mpr hb,hi⟩⟩
  rw [tally, tally, he]

theorem compact_feasible (k : ℕ) :
    (∀ B, ∃ S, Feasible k B S) ↔
      ∃ A : Set ℕ, NtupleCondition A 3 ∧ ∀ N : ℕ, N ≤ (k * (tally A N + 1))^3 := by
  classical
  constructor
  · intro h
    choose S hS using h
    let U := Ultrafilter.of (atTop : Filter ℕ)
    let A := {i | ∀ᶠ B in (U : Filter ℕ), i ∈ S B}
    have agree (i : ℕ) : ∀ᶠ B in (U : Filter ℕ), i ∈ A ↔ i ∈ S B := by
      by_cases hi : i ∈ A
      · exact (show ∀ᶠ B in (U : Filter ℕ), i ∈ S B from hi).mono
          fun B hb ↦ iff_of_true hi hb
      · exact (Ultrafilter.eventually_not.mpr
          (show ¬∀ᶠ B in (U : Filter ℕ), i ∈ S B from hi)).mono
          fun B hb ↦ iff_of_false hi hb
    refine ⟨A, ?_, ?_⟩
    · intro I J hi hj ci cj he
      have sub (L : Multiset ℕ) (hl : ∀ i ∈ L, i ∈ A) :
          ∀ᶠ B in (U : Filter ℕ), ∀ i ∈ L, i ∈ S B := by
        simp_rw [← Multiset.mem_toFinset]
        exact (eventually_all_finset _).mpr fun i h ↦ hl i (Multiset.mem_toFinset.mp h)
      obtain ⟨B,hI,hJ⟩ := ((sub I hi).and (sub J hj)).exists
      exact (hS B).2.1 I J hI hJ ci cj he
    · intro N
      have he : ∀ᶠ B in (U : Filter ℕ), ∀ i ∈ Icc 1 N, i ∈ A ↔ i ∈ (S B : Set ℕ) :=
        (eventually_all_finite (finite_Icc ..)).mpr fun i _ ↦ agree i
      have hg : ∀ᶠ B in (U : Filter ℕ), N ≤ B :=
        (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
      obtain ⟨B,hb,ha⟩ := (hg.and he).exists
      rw [tally_eq ha]
      exact (hS B).2.2 N hb
  · rintro ⟨A,hA,hg⟩ B
    have hf : (A ∩ Icc 1 B).Finite := (finite_Icc ..).subset inter_subset_right
    refine ⟨hf.toFinset, ?_⟩
    unfold Feasible
    rw [hf.coe_toFinset]
    refine ⟨inter_subset_right, hA.subset inter_subset_left, fun N hn ↦ ?_⟩
    have ha : ∀ i ∈ Icc 1 N, i ∈ A ∩ Icc 1 B ↔ i ∈ A :=
      fun i hi ↦ and_iff_left ⟨hi.1,hi.2.trans hn⟩
    rw [tally_eq ha]
    exact hg N

/-- A coarse uniform bound suffices to interpret the real-valued liminf. -/
theorem count_cube {A : Set ℕ} (h : NtupleCondition A 3) (N : ℕ) :
    tally A N ^ 3 ≤ 81 * N := by
  classical
  have hf : (A ∩ Icc 1 N).Finite := (finite_Icc ..).subset inter_subset_right
  let S := hf.toFinset
  let T := S ×ˢ (S ×ˢ S)
  let v := fun p : Triple ↦ p.1 + p.2.1 + p.2.2
  have coord (p : Triple) (hp : p ∈ T) :
      p.1 ∈ A ∩ Icc 1 N ∧ p.2.1 ∈ A ∩ Icc 1 N ∧ p.2.2 ∈ A ∩ Icc 1 N := by
    simpa [T,S] using hp
  have hv (p : Triple) (hp : p ∈ T) : v p ∈ Finset.Icc 1 (3*N) := by
    obtain ⟨⟨_,hx⟩,⟨_,hy⟩,_,hz⟩ := coord p hp
    simp only [mem_Icc] at hx hy hz
    rw [Finset.mem_Icc]
    unfold v
    omega
  let m := fun p : Triple ↦ ({p.1,p.2.1,p.2.2} : Multiset ℕ)
  have hm (p : Triple) (hp : p ∈ T) : ∀ i ∈ m p, i ∈ A := by
    obtain ⟨⟨hx,_⟩,⟨hy,_⟩,hz,_⟩ := coord p hp
    simpa [m] using And.intro hx (And.intro hy hz)
  have hcard : T.card ≤ 27 * (Finset.Icc 1 (3*N)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to hv
    intro t _
    let U := T.filter fun p ↦ v p = t
    change U.card ≤ 27
    by_cases he : U.Nonempty
    · obtain ⟨p,hp⟩ := he
      obtain ⟨hp',hpt⟩ := Finset.mem_filter.mp hp
      let V := (m p).toFinset
      have hc : V.card ≤ 3 := (m p).toFinset_card_le.trans (by simp [m])
      have heq (q : Triple) (hq : q ∈ U) : m q = m p := by
        obtain ⟨hq',hqt⟩ := Finset.mem_filter.mp hq
        apply h _ _ (hm _ hq') (hm _ hp') (by simp [m]) (by simp [m])
        simpa [m,v,add_assoc] using hqt.trans hpt.symm
      have hs : U ⊆ V ×ˢ (V ×ˢ V) := by
        intro q hq
        simp only [Finset.mem_product, V, ← heq q hq]
        simp [m]
      apply (Finset.card_le_card hs).trans
      rw [Finset.card_product, Finset.card_product]
      exact Nat.mul_le_mul hc (Nat.mul_le_mul hc hc)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  rw [tally, ncard_eq_toFinset_card _ hf, pow_succ', pow_two]
  simpa [T,S, Nat.mul_assoc, ← Nat.mul_assoc 27 3 N] using hcard

private theorem cube_root (N : ℕ) : ((N : ℝ) ^ (1/3 : ℝ)) ^ 3 = N := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem ratio_cube (A : Set ℕ) (N : ℕ) : ratio A N ^ 3 = (tally A N : ℝ)^3 / N := by
  rw [ratio, div_pow, cube_root]

theorem ratio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ ratio A N := by unfold ratio; positivity

theorem ratio_cobounded {A : Set ℕ} (h : NtupleCondition A 3) :
    IsCoboundedUnder (· ≥ ·) atTop (ratio A) := by
  apply isCoboundedUnder_ge_of_eventually_le _ (x := 5)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg ..) (by norm_num : (0:ℝ) ≤ 5) (by decide : 3 ≠ 0),
    ratio_cube, div_le_iff₀ (by positivity : (0:ℝ) < N)]
  have hc : (tally A N : ℝ)^3 ≤ 81 * N := by exact_mod_cast count_cube h N
  linarith

theorem zero_criterion {A : Set ℕ} (h : NtupleCondition A 3) :
    atTop.liminf (ratio A) = 0 ↔
      ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, (k * (tally A N + 1))^3 < N := by
  have hn : IsBoundedUnder (· ≥ ·) atTop (ratio A) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ ratio A n
    exact Eventually.of_forall (ratio_nonneg A)
  have hl := le_liminf_of_le (u := ratio A) (ratio_cobounded h)
    (Eventually.of_forall (ratio_nonneg A))
  rw [le_antisymm_iff, and_iff_left hl, liminf_le_iff (ratio_cobounded h) hn]
  constructor
  · intro hz k hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨N,hN,he⟩ := frequently_atTop.mp (hz (1/(2*k)) (by positivity)) ((2*k)^3+1)
    have hr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (2 * (k:ℝ))^3 < N := by exact_mod_cast (show (2*k)^3 < N by omega)
    rw [ratio, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at he
    have h2 : 2 * (k:ℝ) < (N:ℝ)^(1/3:ℝ) :=
      (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
        (by rwa [cube_root])
    have h3 : (k:ℝ) * (tally A N + 1) < (N:ℝ)^(1/3:ℝ) := by linarith
    have h4 := pow_lt_pow_left₀ h3 (by positivity) (by decide : 3 ≠ 0)
    rw [cube_root] at h4
    exact ⟨N, by exact_mod_cast h4⟩
  · intro hz ε hε
    rw [frequently_atTop]
    intro M
    obtain ⟨k,hk⟩ := exists_nat_gt (max (1/ε) (M+1:ℝ))
    obtain ⟨he,hM⟩ := max_lt_iff.mp hk
    have hm : M+1 < k := by exact_mod_cast hM
    have hk0 : 1 ≤ k := by omega
    obtain ⟨N,hN⟩ := hz k hk0
    have hkN : k ≤ N := le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos _))
      ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hN.le)
    have h1 : (k:ℝ) * (tally A N + 1) < (N:ℝ)^(1/3:ℝ) := by
      rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0), cube_root]
      exact_mod_cast hN
    have hk' : (0:ℝ) < k := by positivity
    have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    refine ⟨N, by omega, lt_trans (b := 1/(k:ℝ)) ?_ ?_⟩
    · rw [ratio, div_lt_div_iff₀ (by positivity) hk']
      linarith
    · rw [div_lt_iff₀ hk']
      rw [div_lt_iff₀ hε] at he
      rwa [mul_comm]

theorem finite_iff :
    FiniteObstruction ↔
      ∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
        Filter.atTop.liminf (fun N ↦ (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  constructor
  · intro h A ht _
    apply (zero_criterion ht).mpr
    intro k hk
    obtain ⟨B,hB⟩ := h k hk
    by_contra! he
    obtain ⟨S,hS⟩ := (compact_feasible k).mpr ⟨A,ht,he⟩ B
    exact hB S hS
  · intro h k hk
    by_contra! he
    obtain ⟨A,hA,hg⟩ := (compact_feasible k).mp he
    have hi : A.Infinite := by
      intro hf
      let N := (k * (A.ncard + 1))^3 + 1
      have hle : tally A N ≤ A.ncard := ncard_le_ncard inter_subset_left hf
      have hbad : N ≤ (k * (A.ncard + 1))^3 := (hg N).trans (by gcongr)
      exact Nat.not_succ_le_self _ hbad
    obtain ⟨N,hN⟩ := (zero_criterion hA).mp (h A hA hi) k hk
    exact (hg N).not_gt hN

#print axioms finite_iff
end Erdos41
