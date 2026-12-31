module

public import Erdos41.BanachPacking
public import Erdos41.ClusterBounds
public import Erdos41.ClusterHoles

/-! Density covering bounds and Banach-dense `D₄` hole concentration:
1. `density_covering_lower_bound` and `density_covering_two_thirds` sharpen
   `covering_cubic_bound` from `(n / h)^(1/2)` to `(n / h)^(2/3)` using
   `global_intra_cluster_density_bound` and positive lower density.
2. `banach_dense_cluster_holes` upgrades `cluster_forces_many_d4_holes` from
   one scale per `[H, L H]` to positive lower Banach density of dyadic scales
   for every `m ≥ 1` and `r ≥ 2`, by combining `square_root_packing` with
   `banach_packing_obstruction`. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset
open scoped Classical

/-- **Density covering bound.**
If `S ⊆ A ∩ (h, ∞)` is covered by `I` possibly overlapping intervals
`[x j, x j + h)` with `2 * I.card ≤ S.card`, then
`S.card ^ 2 * tally A h ≤ 6 * h * I.card`. -/
theorem density_covering_lower_bound {A : Set ℕ} (hA : NtupleCondition A 3) {h : ℕ}
    {S I : Finset ℕ} {x : ℕ → ℕ}
    (hcover : ∀ a ∈ S, a ∈ A ∧ ∃ j ∈ I, x j ≤ a ∧ a < x j + h)
    (hgt : ∀ a ∈ S, h < a)
    (hbig : 2 * I.card ≤ S.card) :
    S.card ^ 2 * tally A h ≤ 6 * h * I.card := by
  let f : ℕ → ℕ := fun a ↦
    if hne : (I.filter fun j ↦ x j ≤ a ∧ a < x j + h).Nonempty
    then (I.filter fun j ↦ x j ≤ a ∧ a < x j + h).min' hne
    else 0
  let B : ℕ → Finset ℕ := fun j ↦ S.filter fun a ↦ f a = j
  have hmaps : Set.MapsTo f S I := by
    intro a ha
    obtain ⟨_, j, hj, h1, h2⟩ := hcover a ha
    have hne : (I.filter fun t ↦ x t ≤ a ∧ a < x t + h).Nonempty :=
      ⟨j, mem_filter.mpr ⟨hj, h1, h2⟩⟩
    have hm := min'_mem _ hne
    simpa [f, dite_eq_left hne] using (mem_filter.mp hm).1
  have hsum : ∑ j ∈ I, (B j).card = S.card :=
    (card_eq_sum_card_fiberwise hmaps).symm
  have hdisj : (I : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hne
    rw [Function.onFun, disjoint_left]
    intro a hai haj
    exact hne ((mem_filter.mp hai).2.symm.trans (mem_filter.mp haj).2)
  have hB : ∀ j ∈ I, ∀ a ∈ B j, a ∈ A ∧ x j ≤ a ∧ a < x j + h := by
    intro j _ a ha
    obtain ⟨haS, hfaj⟩ := mem_filter.mp ha
    obtain ⟨haA, j₀, hj₀, h1, h2⟩ := hcover a haS
    have hne : (I.filter fun t ↦ x t ≤ a ∧ a < x t + h).Nonempty :=
      ⟨j₀, mem_filter.mpr ⟨hj₀, h1, h2⟩⟩
    have hm := (mem_filter.mp (min'_mem _ hne)).2
    have hfeq : f a = (I.filter fun t ↦ x t ≤ a ∧ a < x t + h).min' hne := dite_eq_left hne
    rw [← hfeq, hfaj] at hm
    exact ⟨haA, hm⟩
  have hBgt : ∀ j ∈ I, ∀ a ∈ B j, h < a := fun j _ a ha ↦ hgt a (mem_filter.mp ha).1
  have hglob : tally A h * ∑ j ∈ I, (B j).card * ((B j).card - 1) ≤ 3 * h :=
    global_intra_cluster_density_bound hA hdisj hB hBgt
  have hcs : S.card ^ 2 ≤ I.card * ∑ j ∈ I, (B j).card ^ 2 := by
    rw [← hsum]
    have hpair : 2 * (∑ j ∈ I, (B j).card) ^ 2 ≤ 2 * (I.card * ∑ j ∈ I, (B j).card ^ 2) := by
      have h1 : (∑ j ∈ I, (B j).card) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, (B i).card * (B j).card := by
        rw [sq, sum_mul_sum]
      have h2 : ∑ i ∈ I, ∑ j ∈ I, ((B i).card ^ 2 + (B j).card ^ 2) =
          2 * (I.card * ∑ j ∈ I, (B j).card ^ 2) := by
        simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
        ring
      rw [h1, ← h2, mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      zify
      nlinarith [sq_nonneg (((B i).card : ℤ) - (B j).card)]
    omega
  have hsq_split : ∀ m : ℕ, m ^ 2 = m * (m - 1) + m := by
    intro m
    cases m with
    | zero => simp
    | succ r =>
      have : (r + 1) - 1 = r := by omega
      rw [this]; ring
  have hsum_sq : ∑ j ∈ I, (B j).card ^ 2 =
      (∑ j ∈ I, (B j).card * ((B j).card - 1)) + S.card := by
    rw [← hsum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ hsq_split (B j).card
  have hhalf : S.card ^ 2 ≤ 2 * I.card * ∑ j ∈ I, (B j).card * ((B j).card - 1) := by
    rw [hsum_sq, Nat.mul_add] at hcs
    nlinarith only [hcs, hbig]
  calc
    S.card ^ 2 * tally A h
        ≤ (2 * I.card * ∑ j ∈ I, (B j).card * ((B j).card - 1)) * tally A h :=
          Nat.mul_le_mul_right _ hhalf
    _ = 2 * I.card * (tally A h * ∑ j ∈ I, (B j).card * ((B j).card - 1)) := by ring
    _ ≤ 2 * I.card * (3 * h) := Nat.mul_le_mul_left _ hglob
    _ = 6 * h * I.card := by ring

/-- **Two-thirds covering bound.**
Under positive lower density `N ≤ (k * (tally A N + 1)) ^ 3` and `1 ≤ tally A h`,
covering a set `S ⊆ A ∩ (h, ∞)` with `n ≤ (C * S.card) ^ 3` by `I` intervals of
length `h` (with `2 * I.card ≤ S.card`) forces
`n ^ 2 ≤ (12 * k * C ^ 2) ^ 3 * h ^ 2 * I.card ^ 3`. -/
theorem density_covering_two_thirds {A : Set ℕ} {k C h n : ℕ}
    (hA : NtupleCondition A 3) (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3)
    (hh : 1 ≤ h) (ht : 1 ≤ tally A h)
    {S I : Finset ℕ} {x : ℕ → ℕ}
    (hmass : n ≤ (C * S.card) ^ 3)
    (hcover : ∀ a ∈ S, a ∈ A ∧ ∃ j ∈ I, x j ≤ a ∧ a < x j + h)
    (hgt : ∀ a ∈ S, h < a)
    (hbig : 2 * I.card ≤ S.card) :
    n ^ 2 ≤ (12 * k * C ^ 2) ^ 3 * h ^ 2 * I.card ^ 3 := by
  have hcov : S.card ^ 2 * tally A h ≤ 6 * h * I.card :=
    density_covering_lower_bound hA hcover hgt hbig
  have hgrow_h : h ≤ (2 * k * tally A h) ^ 3 := by
    have h1 : tally A h + 1 ≤ 2 * tally A h := by omega
    calc
      h ≤ (k * (tally A h + 1)) ^ 3 := hg h
      _ ≤ (k * (2 * tally A h)) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left k h1) 3
      _ = (2 * k * tally A h) ^ 3 := by ring
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    n ^ 2 * h ≤ ((C * S.card) ^ 3) ^ 2 * (2 * k * tally A h) ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hmass 2) hgrow_h
    _ = (2 * k * C ^ 2) ^ 3 * (S.card ^ 2 * tally A h) ^ 3 := by ring
    _ ≤ (2 * k * C ^ 2) ^ 3 * (6 * h * I.card) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcov 3)
    _ = ((12 * k * C ^ 2) ^ 3 * h ^ 2 * I.card ^ 3) * h := by ring

/-- Canonical square-root separation scale attached to dyadic shell `n`. -/
def shellSep (k n : ℕ) : ℕ :=
  Nat.sqrt (2 ^ n / (densityJump k * (6 * k) ^ 3))

private theorem few_sparse_shell {A : Set ℕ} {S : Finset ℕ} {n b₀ m r d : ℕ}
    (hS : ∀ a ∈ S, a ∈ A ∧ 2 ^ n ≤ a ∧ a < 2 * 2 ^ n)
    (hd : 0 < d) (hd_bd : (2 ^ n) ^ 2 ≤ (r * d) ^ 3)
    (hnot : ¬ GoodShell A (b₀ * m * r) r n) :
    ∃ U : Finset ℕ, (b₀ * m * r * U.card) ^ 3 < 2 ^ n ∧
      (S.filter fun b ↦ (nearPoints S d b).card ≤ m).card ≤ U.card * m := by
  let B := S.filter fun b ↦ (nearPoints S d b).card ≤ m
  let good : Finset ℕ → Prop := fun U ↦ ∀ a ∈ U, ∀ c ∈ U, a < c → (2 ^ n) ^ 2 ≤ (r * (c - a)) ^ 3
  let F := B.powerset.filter good
  have spec (V : Finset ℕ) : V ∈ F ↔ V ⊆ B ∧ good V := by
    simp only [F, mem_filter, mem_powerset]
  obtain ⟨U, hu, hmax⟩ := exists_max_image F Finset.card ⟨∅, by simp [spec, good]⟩
  obtain ⟨sub, sep⟩ := (spec U).mp hu
  have us : U ⊆ S := sub.trans (filter_subset ..)
  refine ⟨U, lt_of_not_ge fun h ↦ hnot ⟨U, fun a ha ↦ hS a (us ha), h, sep⟩, ?_⟩
  have cover : B ⊆ U.biUnion (nearPoints S d) := by
    intro b hb
    by_contra hn
    have far (a : ℕ) (ha : a ∈ U) : b + d ≤ a ∨ a + d ≤ b := by
      by_contra! h
      exact hn (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨(mem_filter.mp hb).1, h.2, h.1⟩⟩)
    have bn : b ∉ U := fun h ↦ by have := far b h; omega
    have mem : insert b U ∈ F := by
      refine (spec _).mpr ⟨insert_subset hb sub, ?_⟩
      intro a ha c hc lt
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hc with rfl | hc'
      · omega
      · have hfc := far c hc'
        have hd_le : d ≤ c - a := by omega
        exact hd_bd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r hd_le) 3)
      · have hfa := far a ha'
        have hd_le : d ≤ c - a := by omega
        exact hd_bd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r hd_le) 3)
      · exact sep a ha' c hc' lt
    have := hmax _ mem
    rw [card_insert_of_notMem bn] at this
    omega
  calc
    B.card ≤ (U.biUnion (nearPoints S d)).card := card_le_card cover
    _ ≤ ∑ b ∈ U, (nearPoints S d b).card := card_biUnion_le
    _ ≤ ∑ _ ∈ U, m := sum_le_sum fun b hb ↦ (mem_filter.mp (sub hb)).2
    _ = U.card * m := by simp

private theorem heavy_shell_in_block {A : Set ℕ} {k t : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) :
    ∃ n : ℕ, t ≤ n ∧ n ≤ t + Nat.log 2 (densityJump k) ∧
      ∃ S : Finset ℕ,
        (∀ a ∈ S, a ∈ A ∧ 2 ^ n ≤ a ∧ a < 2 * 2 ^ n) ∧
        2 ^ n ≤ ((densityJump k + 1) ^ 2 * S.card) ^ 3 ∧
        ∀ a ∈ S, ∀ c ∈ S, a < c → a + shellSep k n ≤ c := by
  let J := densityJump k
  have hJ_pos : 1 ≤ J := by dsimp [J, densityJump]; exact Nat.one_le_pow _ _ (by omega)
  let s_t := Nat.sqrt (2 ^ t / (6 * k) ^ 3)
  have hs_t : (6 * k) ^ 3 * s_t ^ 2 ≤ 2 ^ t := by
    calc
      (6 * k) ^ 3 * s_t ^ 2 ≤ (6 * k) ^ 3 * (2 ^ t / (6 * k) ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ ≤ 2 ^ t := Nat.mul_div_le _ _
  -- Reconstruct a packed slice in (2^t, J * 2^t] directly using tag_count + gap_window_cube
  let T := (Ioc (2 ^ t) (J * 2 ^ t)).filter (· ∈ A)
  let P := (T ×ˢ T).filter fun z ↦ z.1 < z.2 ∧ z.2 - z.1 < s_t
  have hp : GapFamily A 0 s_t P := by
    intro z hz
    simp only [P, T, mem_filter, mem_product] at hz
    exact ⟨hz.1.1.2, hz.1.2.2, hz.2.1, Nat.zero_le _, by simpa using hz.2.2⟩
  have hP_bd : P.card ^ 3 ≤ 2 ^ t := (gap_window_cube hA hp (hg s_t)).trans hs_t
  have hT_mass : 10 ^ 3 * 2 ^ t ≤ T.card ^ 3 := by
    have htag : J * 2 ^ t ≤ (2 * k * T.card) ^ 3 :=
      density_tag_count hA hk hg (pow_pos (by decide) t) rfl
    dsimp [J, densityJump] at htag
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 * k) ^ 3 by positivity)
    linarith only [htag]
  let U := T \ P.image Prod.fst
  have hU_mass : 2 ^ t ≤ U.card ^ 3 := by
    have hu : T.card ≤ U.card + P.card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
    by_contra! hl
    have ht : T.card ^ 3 ≤ (2 * max U.card P.card) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at ht
    rcases le_total U.card P.card with h | h
    · rw [max_eq_right h] at ht; omega
    · rw [max_eq_left h] at ht; omega
  let I := range (J + 1)
  let f (b : ℕ) := b / 2 ^ t
  have maps (b : ℕ) (hb : b ∈ U) : f b ∈ I := by
    have hb_hi := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hb).1).1).2
    refine mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos (by decide) t)).mpr ?_)
    have : (J + 1) * 2 ^ t = J * 2 ^ t + 2 ^ t := by ring
    have : 0 < 2 ^ t := pow_pos (by decide) t
    omega
  let V (i : ℕ) := U.filter fun b ↦ f b = i
  obtain ⟨i, _, hi⟩ := exists_max_image I (fun j ↦ (V j).card) (by simp [I])
  have hm : U.card ≤ (J + 1) * (V i).card := by
    have h := card_le_mul_card_image_of_maps_to maps (V i).card hi
    simpa [I, mul_comm] using h
  have hV_mass : 2 ^ t ≤ ((J + 1) * (V i).card) ^ 3 :=
    hU_mass.trans (Nat.pow_le_pow_left hm 3)
  have hV_ne : (V i).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty] at hV_mass
    simp at hV_mass
  obtain ⟨a₀, ha₀⟩ := hV_ne
  have ha₀_U : a₀ ∈ U := (mem_filter.mp ha₀).1
  have ha₀_div : a₀ / 2 ^ t = i := (mem_filter.mp ha₀).2
  have ha₀_Ioc := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp ha₀_U).1).1
  have hi_pos : 1 ≤ i := by
    rw [← ha₀_div]
    exact Nat.div_pos ha₀_Ioc.1.le (pow_pos (by decide) t)
  have hi_le_J : i ≤ J := by
    have h1 := Nat.div_le_div_right ha₀_Ioc.2 (c := 2 ^ t)
    rw [Nat.mul_div_cancel _ (pow_pos (by decide) t)] at h1
    omega
  let m_i := Nat.log 2 i
  let n := t + m_i
  have hm_le : m_i ≤ Nat.log 2 J := Nat.log_mono_right hi_le_J
  have h2m_le_i : 2 ^ m_i ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hi_lt_2m : i < 2 ^ (m_i + 1) := Nat.lt_pow_succ_log_self (by decide) i
  have h2n_le : 2 ^ n ≤ J * 2 ^ t := by
    calc
      2 ^ n = 2 ^ m_i * 2 ^ t := by dsimp [n]; rw [pow_add, mul_comm]
      _ ≤ i * 2 ^ t := Nat.mul_le_mul_right _ h2m_le_i
      _ ≤ J * 2 ^ t := Nat.mul_le_mul_right _ hi_le_J
  refine ⟨n, by omega, by dsimp [n, m_i, J] at hm_le ⊢; omega, V i, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨haU, ha_div⟩ := mem_filter.mp ha
    have haA := (mem_filter.mp (mem_sdiff.mp haU).1).2
    have hdm := Nat.div_add_mod a (2 ^ t)
    have hml := Nat.mod_lt a (pow_pos (by decide : 0 < 2) t)
    change a / 2 ^ t = i at ha_div
    rw [ha_div] at hdm
    have hlo : 2 ^ n ≤ a := by
      calc
        2 ^ n = 2 ^ m_i * 2 ^ t := by dsimp [n]; rw [pow_add, mul_comm]
        _ ≤ i * 2 ^ t := Nat.mul_le_mul_right _ h2m_le_i
        _ = 2 ^ t * i := mul_comm _ _
        _ ≤ 2 ^ t * i + a % 2 ^ t := Nat.le_add_right _ _
        _ = a := hdm
    have hhi : a < 2 * 2 ^ n := by
      have hi1 : i + 1 ≤ 2 ^ (m_i + 1) := hi_lt_2m
      calc
        a = 2 ^ t * i + a % 2 ^ t := hdm.symm
        _ < 2 ^ t * i + 2 ^ t := Nat.add_lt_add_left hml _
        _ = (i + 1) * 2 ^ t := by ring
        _ ≤ 2 ^ (m_i + 1) * 2 ^ t := Nat.mul_le_mul_right _ hi1
        _ = 2 * 2 ^ n := by dsimp [n]; rw [pow_succ, pow_add]; ring
    exact ⟨haA, hlo, hhi⟩
  · have hJ_le_cube : J ≤ (J + 1) ^ 3 := by
      calc J ≤ J + 1 := Nat.le_succ J
        _ = (J + 1) ^ 1 := (pow_one _).symm
        _ ≤ (J + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      2 ^ n ≤ J * 2 ^ t := h2n_le
      _ ≤ (J + 1) ^ 3 * ((J + 1) * (V i).card) ^ 3 := Nat.mul_le_mul hJ_le_cube hV_mass
      _ = ((J + 1) ^ 2 * (V i).card) ^ 3 := by ring
  · intro a ha c hc hac
    have hsep_st : a + s_t ≤ c := by
      obtain ⟨hat, ha'⟩ := mem_sdiff.mp (mem_filter.mp ha).1
      have hct := (mem_sdiff.mp (mem_filter.mp hc).1).1
      by_contra! hlt
      exact ha' (mem_image.mpr ⟨(a, c),
        mem_filter.mpr ⟨mem_product.mpr ⟨hat, hct⟩, hac, by dsimp; omega⟩, rfl⟩)
    have hsep_le : shellSep k n ≤ s_t := by
      dsimp [shellSep, s_t]
      apply Nat.sqrt_le_sqrt
      have hmul : 2 ^ n / J ≤ 2 ^ t :=
        (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by linarith only [h2n_le])
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right hmul
    omega

/-- **Banach-dense `D₄` hole concentration.**
Upgrades `cluster_forces_many_d4_holes` from one scale per `[H, L H]` to a
set of dyadic exponents of uniform positive lower Banach density `≥ 1 / (2 * W)`:
for every positive-density `B₃` set (`N ≤ (k * (tally A N + 1)) ^ 3`), there
exist constants `W, b₀ ≥ 1` (depending only on `k`) such that for every `m ≥ 1`
and `r ≥ 2`, there is a threshold `T₀ ≥ 1` such that EVERY interval `[N₀, N₀ + T)`
with `T ≥ T₀` contains at least `T / (2 * W)` dyadic exponents `n` where, for
every `d` with `(2 ^ n) ^ 2 ≤ (r * d) ^ 3`:
1. `m ^ 3 * 2 ^ n ≤ (4 * b₀ * |([shellSep k n, d) \ D₄(A ∩ [1, 2^n - 1]))|) ^ 3`, and
2. there is a `shellSep k n`-separated cluster `C₀ ⊆ A ∩ [2^n, 2^(n+1))` of size
   `> m` in a length-`2d` window whose pairwise differences lie in `[shellSep k n, 2d)`
   and miss `D₄(A ∩ [1, 2^n - 1])`. -/
theorem banach_dense_cluster_holes {A : Set ℕ} {k : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) :
    ∃ W b₀ : ℕ, 1 ≤ W ∧ 1 ≤ b₀ ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ N₀ T : ℕ, T₀ ≤ T →
      T ≤ 2 * W * ((Ico N₀ (N₀ + T)).filter fun n ↦
        ∀ d : ℕ, (2 ^ n) ^ 2 ≤ (r * d) ^ 3 →
          m ^ 3 * 2 ^ n ≤
            (4 * b₀ * ((Ico (shellSep k n) d).filter fun h ↦
              ¬ InD4 (A ∩ Set.Icc 1 (2 ^ n - 1)) h).card) ^ 3 ∧
          ∃ (C₀ : Finset ℕ) (x₀ : ℕ), m < C₀.card ∧
            (∀ a ∈ C₀, a ∈ A ∧ 2 ^ n ≤ a ∧ a < 2 * 2 ^ n ∧ a < x₀ + d ∧ x₀ < a + d) ∧
            (∀ a ∈ C₀, ∀ c ∈ C₀, a < c →
              shellSep k n ≤ c - a ∧ c - a < 2 * d ∧
              ¬ InD4 (A ∩ Set.Icc 1 (2 ^ n - 1)) (c - a))).card := by
  let W := Nat.log 2 (densityJump k) + 1
  let b₀ := (densityJump k + 1) ^ 2
  have hW_pos : 1 ≤ W := by omega
  have hb₀_pos : 1 ≤ b₀ := by dsimp [b₀]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨W, b₀, hW_pos, hb₀_pos, ?_⟩
  intro m r hm hr
  obtain ⟨T_bp, hT_bp, hbanach⟩ :=
    banach_packing_obstruction (b₀ * m * r) r (4 * W)
      (Nat.mul_pos (Nat.mul_pos hb₀_pos hm) (by omega)) (by omega) (by omega)
  refine ⟨max T_bp (4 * W), by omega, ?_⟩
  intro N₀ T hT
  have hT1 : T_bp ≤ T := (le_max_left ..).trans hT
  have hT2 : 4 * W ≤ T := (le_max_right ..).trans hT
  let isGoodHoles (n : ℕ) : Prop :=
    ∀ d : ℕ, (2 ^ n) ^ 2 ≤ (r * d) ^ 3 →
      m ^ 3 * 2 ^ n ≤
        (4 * b₀ * ((Ico (shellSep k n) d).filter fun h ↦
          ¬ InD4 (A ∩ Set.Icc 1 (2 ^ n - 1)) h).card) ^ 3 ∧
      ∃ (C₀ : Finset ℕ) (x₀ : ℕ), m < C₀.card ∧
        (∀ a ∈ C₀, a ∈ A ∧ 2 ^ n ≤ a ∧ a < 2 * 2 ^ n ∧ a < x₀ + d ∧ x₀ < a + d) ∧
        (∀ a ∈ C₀, ∀ c ∈ C₀, a < c →
          shellSep k n ≤ c - a ∧ c - a < 2 * d ∧
          ¬ InD4 (A ∩ Set.Icc 1 (2 ^ n - 1)) (c - a))
  let isHeavy (n : ℕ) : Prop :=
    ∃ S : Finset ℕ,
      (∀ a ∈ S, a ∈ A ∧ 2 ^ n ≤ a ∧ a < 2 * 2 ^ n) ∧
      2 ^ n ≤ (b₀ * S.card) ^ 3 ∧
      ∀ a ∈ S, ∀ c ∈ S, a < c → a + shellSep k n ≤ c
  let H := (Ico N₀ (N₀ + T)).filter isHeavy
  let B := (Ico N₀ (N₀ + T)).filter (GoodShell A (b₀ * m * r) r)
  let R := (Ico N₀ (N₀ + T)).filter isGoodHoles
  -- Step 1: H.card ≥ T / W by partitioning into disjoint blocks of length W
  have hH_card : T / W ≤ H.card := by
    let Q := T / W
    have hdisj_b : ((range Q : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun q ↦ Ico (N₀ + q * W) (N₀ + (q + 1) * W) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro z hz1 hz2
      have h1 := mem_Ico.mp hz1
      have h2 := mem_Ico.mp hz2
      rcases lt_or_gt_of_ne hne with lt | gt
      · have : (q₁ + 1) * W ≤ q₂ * W := Nat.mul_le_mul_right W lt; omega
      · have : (q₂ + 1) * W ≤ q₁ * W := Nat.mul_le_mul_right W gt; omega
    have hpick (q : ℕ) (hq : q ∈ range Q) :
        ∃ n ∈ Ico (N₀ + q * W) (N₀ + (q + 1) * W), n ∈ H := by
      obtain ⟨n, hn1, hn2, hS⟩ := heavy_shell_in_block (t := N₀ + q * W) hA hk hg
      have hn_lt : n < N₀ + (q + 1) * W := by dsimp [W] at hn2 ⊢; rw [Nat.add_mul, one_mul]; omega
      have hq_lt : q + 1 ≤ Q := mem_range.mp hq
      have hQW : Q * W ≤ T := Nat.div_mul_le_self T W
      have hn_T : n < N₀ + T := by
        calc n < N₀ + (q + 1) * W := hn_lt
          _ ≤ N₀ + Q * W := Nat.add_le_add_left (Nat.mul_le_mul_right W hq_lt) N₀
          _ ≤ N₀ + T := Nat.add_le_add_left hQW N₀
      exact ⟨n, mem_Ico.mpr ⟨hn1, hn_lt⟩, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hn_T⟩, hS⟩⟩
    choose f hf_blk hf_H using hpick
    have hinj : Set.InjOn (fun q ↦ if h : q ∈ range Q then f q h else 0) (range Q) := by
      intro q₁ hq₁ q₂ hq₂ he
      have hq₁' : q₁ ∈ range Q := mem_coe.mp hq₁
      have hq₂' : q₂ ∈ range Q := mem_coe.mp hq₂
      dsimp at he
      rw [dite_eq_left hq₁', dite_eq_left hq₂'] at he
      by_contra hne
      exact disjoint_left.mp (hdisj_b hq₁ hq₂ hne) (hf_blk q₁ hq₁') (he ▸ hf_blk q₂ hq₂')
    have hmaps : Set.MapsTo (fun q ↦ if h : q ∈ range Q then f q h else 0) (range Q) H := by
      intro q hq
      have hq' : q ∈ range Q := mem_coe.mp hq
      dsimp
      rw [dite_eq_left hq']
      exact hf_H q hq'
    simpa [card_range] using card_le_card_of_injOn _ hmaps hinj
  -- Step 2: B.card ≤ T / (4 * W) by Banach packing obstruction
  have hB_card : 4 * W * B.card ≤ T := hbanach A hA N₀ T hT1
  -- Step 3: H \ B ⊆ R via few_sparse_shell + disjoint_diff_not_inD4
  have hsub_R : H \ B ⊆ R := by
    intro n hn
    obtain ⟨hnH, hnB⟩ := mem_sdiff.mp hn
    obtain ⟨hnI, S, hS_mem, hS_mass, hS_sep⟩ := mem_filter.mp hnH
    have hnot : ¬ GoodShell A (b₀ * m * r) r n := fun h ↦ hnB (mem_filter.mpr ⟨hnI, h⟩)
    refine mem_filter.mpr ⟨hnI, ?_⟩
    intro d hd
    have hd_pos : 0 < d := by
      by_contra h0
      have hz : d = 0 := by omega
      simp [hz] at hd
    obtain ⟨U, hU_lt, hbad_le⟩ := few_sparse_shell hS_mem hd_pos hd hnot
    let Bad := S.filter fun b ↦ (nearPoints S d b).card ≤ m
    let Good := S.filter fun b ↦ m < (nearPoints S d b).card
    have hbad_lt : r * Bad.card < S.card := by
      have hlt : b₀ * m * r * U.card < b₀ * S.card :=
        lt_of_not_ge fun h ↦ hU_lt.not_ge (hS_mass.trans (Nat.pow_le_pow_left h 3))
      by_contra! he
      apply hlt.not_ge
      calc
        b₀ * m * r * U.card = b₀ * r * (U.card * m) := by ring
        _ ≥ b₀ * r * Bad.card := Nat.mul_le_mul_left _ hbad_le
        _ = b₀ * (r * Bad.card) := by ring
        _ ≥ b₀ * S.card := Nat.mul_le_mul_left _ he
    have hpart : Good.card + Bad.card = S.card := by
      have hcomp : Bad = S.filter fun b ↦ ¬ m < (nearPoints S d b).card := by
        ext b; simp [Bad, not_lt]
      rw [hcomp]
      exact card_filter_add_card_filter_not (s := S) (fun b ↦ m < (nearPoints S d b).card)
    have hS_pos : 0 < S.card := by
      by_contra h0
      have hz : S.card = 0 := by omega
      rw [hz] at hS_mass
      simp at hS_mass
    have hS_le_2Good : S.card ≤ 2 * Good.card := by
      have : 2 * Bad.card ≤ r * Bad.card := Nat.mul_le_mul_right _ hr
      omega
    have hGood_ne : Good.Nonempty := card_pos.mp (by omega)
    let Pairs := (S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < d
    let Adj := Good.sigma fun b ↦ (nearPoints S d b).erase b
    have hAdj_lb : m * Good.card ≤ Adj.card := by
      rw [card_sigma]
      calc
        m * Good.card = ∑ _ ∈ Good, m := by simp [mul_comm]
        _ ≤ ∑ b ∈ Good, ((nearPoints S d b).erase b).card := by
          refine sum_le_sum fun b hb ↦ ?_
          obtain ⟨hbS, hbm⟩ := mem_filter.mp hb
          have hself : b ∈ nearPoints S d b := mem_filter.mpr ⟨hbS, by omega, by omega⟩
          rw [card_erase_of_mem hself]
          omega
    let f : (Σ _ : ℕ, ℕ) → (ℕ × ℕ) × Bool := fun q ↦
      (if q.1 < q.2 then (q.1, q.2) else (q.2, q.1), decide (q.1 < q.2))
    have hmaps_adj : Set.MapsTo f (↑Adj : Set (Σ _ : ℕ, ℕ))
        (↑(Pairs ×ˢ (univ : Finset Bool)) : Set ((ℕ × ℕ) × Bool)) := by
      rintro ⟨b, c⟩ hq
      obtain ⟨hbG, hcE⟩ := mem_sigma.mp (mem_coe.mp hq)
      have hbS := (mem_filter.mp hbG).1
      obtain ⟨hcb, hcN⟩ := mem_erase.mp hcE
      obtain ⟨hcS, h1, h2⟩ := mem_filter.mp hcN
      rw [mem_coe, mem_product]
      refine ⟨mem_filter.mpr ⟨?_, ?_⟩, mem_univ _⟩
      · dsimp [f]; split_ifs <;> exact mem_product.mpr ⟨by assumption, by assumption⟩
      · by_cases hlt : b < c
        · dsimp only [f]; simp only [ite_eq_left hlt] at *; exact ⟨hlt, by omega⟩
        · dsimp only [f]; simp only [ite_eq_right hlt] at *; exact ⟨by omega, by omega⟩
    have hinj_adj : Set.InjOn f (↑Adj : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨b, c⟩ hq ⟨b', c'⟩ hq' he
      have hcb := (mem_erase.mp (mem_sigma.mp (mem_coe.mp hq)).2).1
      have hcb' := (mem_erase.mp (mem_sigma.mp (mem_coe.mp hq')).2).1
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp [f] at h1 h2
      have hcmp : b < c ↔ b' < c' := by simpa using h2
      by_cases hlt : b < c
      · have hlt' : b' < c' := hcmp.mp hlt
        simp only [ite_eq_left hlt, ite_eq_left hlt'] at h1
        cases h1; rfl
      · have hlt' : ¬ b' < c' := mt hcmp.mpr hlt
        simp only [ite_eq_right hlt, ite_eq_right hlt'] at h1
        cases h1; rfl
    have hAdj_ub : Adj.card ≤ 2 * Pairs.card := by
      have h := card_le_card_of_injOn f hmaps_adj hinj_adj
      simpa [card_product, mul_comm] using h
    let Holes := (Ico (shellSep k n) d).filter fun h ↦ ¬ InD4 (A ∩ Set.Icc 1 (2 ^ n - 1)) h
    have hS_clean : Clean S := ntuple_clean hA fun a ha ↦ (hS_mem a ha).1
    have hmaps_p : Set.MapsTo (fun p : ℕ × ℕ ↦ p.2 - p.1)
        (↑Pairs : Set (ℕ × ℕ)) (↑Holes : Set ℕ) := by
      rintro ⟨a, b⟩ hp
      obtain ⟨hab_mem, hlt, hdiff⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨haS, hbS⟩ := mem_product.mp hab_mem
      obtain ⟨haA, ha_ge, _⟩ := hS_mem a haS
      obtain ⟨hbA, hb_ge, _⟩ := hS_mem b hbS
      rw [mem_coe]
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, hdiff⟩, ?_⟩
      · dsimp only; have := hS_sep a haS b hbS hlt; omega
      · exact disjoint_diff_not_inD4 hA Set.inter_subset_left haA hbA hlt
          (fun h ↦ by have := h.2.2; omega)
          (fun h ↦ by have := h.2.2; omega)
    have hinj_p : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1) (↑Pairs : Set (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
      obtain ⟨hab_mem, hlt, _⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hab'_mem, hlt', _⟩ := mem_filter.mp (mem_coe.mp hp')
      obtain ⟨haS, hbS⟩ := mem_product.mp hab_mem
      obtain ⟨ha'S, hb'S⟩ := mem_product.mp hab'_mem
      dsimp at he hlt hlt'
      have hpair := hS_clean.pair haS hb'S ha'S hbS (by omega : a + b' = a' + b)
      have haa' : a = a' := hpair.resolve_right (by omega)
      exact Prod.ext haa' (by omega)
    have hPairs_le : Pairs.card ≤ Holes.card := card_le_card_of_injOn _ hmaps_p hinj_p
    have hmS_le : m * S.card ≤ 4 * Holes.card := by
      nlinarith only [hS_le_2Good, hAdj_lb, hAdj_ub, hPairs_le]
    have hcube : m ^ 3 * 2 ^ n ≤ (4 * b₀ * Holes.card) ^ 3 := by
      calc
        m ^ 3 * 2 ^ n ≤ m ^ 3 * (b₀ * S.card) ^ 3 := Nat.mul_le_mul_left _ hS_mass
        _ = (b₀ * (m * S.card)) ^ 3 := by ring
        _ ≤ (b₀ * (4 * Holes.card)) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left b₀ hmS_le) 3
        _ = (4 * b₀ * Holes.card) ^ 3 := by ring
    obtain ⟨x₀, hx₀⟩ := hGood_ne
    refine ⟨hcube, nearPoints S d x₀, x₀, (mem_filter.mp hx₀).2, ?_, ?_⟩
    · intro a ha
      obtain ⟨haS, h1, h2⟩ := mem_filter.mp ha
      obtain ⟨haA, ha_lo, ha_hi⟩ := hS_mem a haS
      exact ⟨haA, ha_lo, ha_hi, h1, h2⟩
    · intro a ha c hc hac
      obtain ⟨haS, ha1, ha2⟩ := mem_filter.mp ha
      obtain ⟨hcS, hc1, hc2⟩ := mem_filter.mp hc
      obtain ⟨haA, ha_lo, _⟩ := hS_mem a haS
      obtain ⟨hcA, hc_lo, _⟩ := hS_mem c hcS
      have hs_le := hS_sep a haS c hcS hac
      refine ⟨by omega, by omega, ?_⟩
      exact disjoint_diff_not_inD4 hA Set.inter_subset_left haA hcA hac
        (fun h ↦ by have := h.2.2; omega)
        (fun h ↦ by have := h.2.2; omega)
  -- Step 4: Combine cardinality bounds: T ≤ 2 * W * R.card
  have hdiff_le : H.card ≤ (H \ B).card + B.card := card_le_card_sdiff_add_card
  have hdiff_R : (H \ B).card ≤ R.card := card_le_card hsub_R
  have hT_le_div : T ≤ W * (T / W) + W := by
    have h1 := Nat.div_add_mod T W
    have h2 := Nat.mod_lt T hW_pos
    linarith only [h1, h2]
  have h4WR : 4 * W * (H.card - B.card) ≤ 4 * W * R.card := by
    apply Nat.mul_le_mul_left
    omega
  have h4WH : 4 * (T - W) ≤ 4 * W * H.card := by
    have h1 : T - W ≤ W * (T / W) := by omega
    have h2 : W * (T / W) ≤ W * H.card := Nat.mul_le_mul_left W hH_card
    calc 4 * (T - W) ≤ 4 * (W * H.card) := Nat.mul_le_mul_left 4 (h1.trans h2)
      _ = 4 * W * H.card := by ring
  have hfinal : 4 * (T - W) - T ≤ 4 * W * R.card := by
    have hsub_sum : H.card ≤ (H.card - B.card) + B.card := by omega
    have hmul_sum : 4 * W * H.card ≤ 4 * W * (H.card - B.card) + 4 * W * B.card := by
      calc 4 * W * H.card ≤ 4 * W * ((H.card - B.card) + B.card) := Nat.mul_le_mul_left _ hsub_sum
        _ = 4 * W * (H.card - B.card) + 4 * W * B.card := by ring
    omega
  have h2T : 2 * T ≤ 4 * W * R.card := by omega
  have hdiv : 2 * T ≤ 2 * (2 * W * R.card) := by linarith only [h2T]
  exact Nat.le_of_mul_le_mul_left hdiv (by decide : 0 < 2)

#print axioms density_covering_lower_bound
#print axioms density_covering_two_thirds
#print axioms banach_dense_cluster_holes
end Erdos41
