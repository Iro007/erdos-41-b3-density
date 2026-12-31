module

public import Erdos41.Neighbors
public import Erdos41.Spacing

/-! Connecting `rich_between` and `common_rich_shift` directly to the positive
lower-density hypothesis `∀ N, N ≤ (k * (tally A N + 1)) ^ 3`. All blocks,
separated low sets, and shift intervals are built from `A(N)`. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- Any finite subset of a `B₃` set satisfies `Clean`. -/
theorem ntuple_clean {A : Set ℕ} (hA : NtupleCondition A 3) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ∈ A) : Clean S := by
  intro a b c x y z ha hb hc hx hy hz he
  have hm : ({a, b, c} : Multiset ℕ) = {x, y, z} := by
    apply hA
    · simpa using And.intro (hS a ha) (And.intro (hS b hb) (hS c hc))
    · simpa using And.intro (hS x hx) (And.intro (hS y hy) (hS z hz))
    · simp
    · simp
    · simpa [add_assoc] using he
  have ht : a ∈ ({x, y, z} : Multiset ℕ) := hm ▸ (by simp : a ∈ ({a, b, c} : Multiset ℕ))
  simpa using ht

/-- Translating both shifts by the same natural number preserves the overlap size. -/
theorem translates_inter_add_right (T U : Finset ℕ) (v w d : ℕ) :
    (translates T U (v + d) ∩ translates T U (w + d)).card =
    (translates T U v ∩ translates T U w).card := by
  have heq : translates T U (v + d) ∩ translates T U (w + d) =
      (translates T U v ∩ translates T U w).image (· + d) := by
    ext q
    simp only [mem_inter, mem_translates, mem_image]
    constructor
    · rintro ⟨⟨x, hx, y, hy, h1⟩, ⟨z, hz, u, hu, h2⟩⟩
      exact ⟨v + x + y, ⟨⟨x, hx, y, hy, rfl⟩, ⟨z, hz, u, hu, by omega⟩⟩, by omega⟩
    · rintro ⟨p, ⟨⟨x, hx, y, hy, h1⟩, ⟨z, hz, u, hu, h2⟩⟩, rfl⟩
      exact ⟨⟨x, hx, y, hy, by omega⟩, ⟨z, hz, u, hu, by omega⟩⟩
  rw [heq, card_image_of_injective _ (add_left_injective d)]

private theorem translates_inter_eq_of_add (T U : Finset ℕ) {v w v' w' d : ℕ}
    (hv : v = v' + d) (hw : w = w' + d) :
    (translates T U v' ∩ translates T U w').card =
    (translates T U v ∩ translates T U w).card := by
  rw [hv, hw, translates_inter_add_right]

/-- Multiplicative step guaranteeing a positive-density `B₃` slice in `(u, densityJump k * u]`. -/
def densityJump (k : ℕ) : ℕ := (20 * k) ^ 3

/-- Overlap parameter `q` paired with `densityJump k`. -/
def densityQ (k : ℕ) : ℕ := 24 * (6 * k) ^ 3

private theorem densityJump_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ densityJump k := by
  unfold densityJump
  exact Nat.one_le_pow _ _ (by omega)

private theorem densityQ_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ densityQ k := by
  unfold densityQ
  exact Nat.mul_pos (by decide) (pow_pos (by omega) 3)

/-- Lower density supplies a critical-size slice in `(u, densityJump k * u]`. -/
theorem density_tag_count {A : Set ℕ} [DecidablePred (· ∈ A)] {k u v : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3)
    (hu : 0 < u) (hv : v = densityJump k * u) :
    v ≤ (2 * k * ((Ioc u v).filter (· ∈ A)).card) ^ 3 := by
  have huv : u ≤ v := hv.symm ▸ Nat.le_mul_of_pos_left u (densityJump_pos hk)
  have hc : (tally A u + 1) ^ 3 ≤ 648 * u := by
    rcases Nat.eq_zero_or_pos (tally A u) with h0 | h0
    · rw [h0]; norm_num; omega
    calc
      _ ≤ (2 * tally A u) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * (tally A u) ^ 3 := by ring
      _ ≤ 648 * u := by linarith only [count_cube hA u]
  have hd : (k * (2 * (tally A u + 1))) ^ 3 ≤ v := by
    rw [hv, densityJump]
    linarith only [Nat.mul_le_mul_left (8 * k ^ 3) hc, Nat.zero_le (k ^ 3 * u)]
  have hd' := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hd.trans (hg v))
  have h2 := Nat.le_of_mul_le_mul_left hd' hk
  refine (hg v).trans (Nat.pow_le_pow_left ?_ 3)
  rw [mul_comm 2 k, mul_assoc]
  apply Nat.mul_le_mul_left
  have := tally_split A huv
  omega

/-- Extract two disjoint equal-sized seed sets from `(u, densityJump k * u]`. -/
theorem density_block_seeds {A : Set ℕ} {k u : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) (hu : 0 < u) :
    ∃ (T U : Finset ℕ) (r : ℕ),
      Seeds T U r (densityJump k * u + 1) ∧ 0 < r ∧
      12 * (densityJump k * u + 1) ≤ densityQ k * r ^ 3 ∧
      ∀ a ∈ T ∪ U, a ∈ A ∧ u < a ∧ a ≤ densityJump k * u := by
  classical
  let v := densityJump k * u
  let X := v + 1
  let B := (Ioc u v).filter (· ∈ A)
  have htag : v ≤ (2 * k * B.card) ^ 3 := density_tag_count hA hk hg hu rfl
  have hB10 : 10 ≤ B.card := by
    have h1 : (20 * k) ^ 3 ≤ (2 * k * B.card) ^ 3 := by
      calc
        (20 * k) ^ 3 = densityJump k * 1 := by simp [densityJump]
        _ ≤ densityJump k * u := Nat.mul_le_mul_left _ hu
        _ = v := rfl
        _ ≤ (2 * k * B.card) ^ 3 := htag
    have h2 := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h1
    nlinarith only [h2, hk]
  let r := B.card / 2
  have hr_pos : 0 < r := by omega
  have hr_le : r ≤ B.card := by omega
  have hB_le : B.card ≤ 3 * r := by omega
  obtain ⟨T, hTB, hTc⟩ := exists_subset_card_eq hr_le
  have hsdiff : r ≤ (B \ T).card := by
    have hpart := card_sdiff_add_card_eq_card hTB
    omega
  obtain ⟨U, hUBT, hUc⟩ := exists_subset_card_eq hsdiff
  have hUB : U ⊆ B := hUBT.trans sdiff_subset
  have hsep : Disjoint T U :=
    disjoint_left.mpr fun a haT haU ↦ (mem_sdiff.mp (hUBT haU)).2 haT
  have hTU_mem : ∀ a ∈ T ∪ U, a ∈ A ∧ u < a ∧ a ≤ v := by
    intro a ha
    have haB : a ∈ B := by
      rcases mem_union.mp ha with hT | hU
      · exact hTB hT
      · exact hUB hU
    obtain ⟨hI, hA'⟩ := mem_filter.mp haB
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    exact ⟨hA', h1, h2⟩
  have hsmall : T ∪ U ⊆ range X := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (hTU_mem a ha).2.2)
  have hclean : Clean (T ∪ U) := ntuple_clean hA fun a ha ↦ (hTU_mem a ha).1
  have hseeds : Seeds T U r X := ⟨hTc, hUc, hsmall, hsep, hclean⟩
  have hv_pos : 1 ≤ v := Nat.mul_pos (densityJump_pos hk) hu
  have hq : 12 * X ≤ densityQ k * r ^ 3 := by
    have h1 : v ≤ (6 * k * r) ^ 3 :=
      htag.trans (Nat.pow_le_pow_left (by nlinarith only [hB_le, hk]) 3)
    calc
      12 * X ≤ 24 * v := by dsimp [X]; omega
      _ ≤ 24 * (6 * k * r) ^ 3 := Nat.mul_le_mul_left 24 h1
      _ = densityQ k * r ^ 3 := by unfold densityQ; ring
  exact ⟨T, U, r, hseeds, hr_pos, hq, hTU_mem⟩

private theorem volume_from_cube {q X Vcard r : ℕ} (hq : 0 < q)
    (h1 : 12 * X ≤ q * r ^ 3) (h2 : 2 * q ^ 2 * X ≤ Vcard ^ 3) :
    6 * X ≤ Vcard * r ^ 2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hq 2)
  calc
    q ^ 2 * (6 * X) ^ 3 = 108 * (2 * q ^ 2 * X) * X ^ 2 := by ring
    _ ≤ 108 * Vcard ^ 3 * X ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ ≤ 144 * Vcard ^ 3 * X ^ 2 := by linarith only [Nat.zero_le (Vcard ^ 3 * X ^ 2)]
    _ = Vcard ^ 3 * (12 * X) ^ 2 := by ring
    _ ≤ Vcard ^ 3 * (q * r ^ 3) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = q ^ 2 * (Vcard * r ^ 2) ^ 3 := by ring

/-- Extract an `L`-separated subset of `A ∩ (H, densityJump k * H]` with at least `H^(1/3)` points. -/
theorem density_separated_low {A : Set ℕ} {k H L : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3)
    (hH : 0 < H) (hL : (6 * k) ^ 3 * L ^ 2 ≤ H) :
    ∃ S₀ : Finset ℕ, H ≤ S₀.card ^ 3 ∧
      (∀ s ∈ S₀, s ∈ A ∧ H < s ∧ s ≤ densityJump k * H) ∧
      ∀ s ∈ S₀, ∀ s' ∈ S₀, s < s' → s + L ≤ s' := by
  classical
  let Tlow := (Ioc H (densityJump k * H)).filter (· ∈ A)
  let P := (Tlow ×ˢ Tlow).filter fun z ↦ z.1 < z.2 ∧ z.2 - z.1 < L
  have hp : GapFamily A 0 L P := by
    intro z hz
    simp only [P, Tlow, mem_filter, mem_product] at hz
    exact ⟨hz.1.1.2, hz.1.2.2, hz.2.1, Nat.zero_le _, by simpa using hz.2.2⟩
  have small : P.card ^ 3 ≤ H := (gap_window_cube hA hp (hg L)).trans hL
  have mass : 10 ^ 3 * H ≤ Tlow.card ^ 3 := by
    have hT : densityJump k * H ≤ (2 * k * Tlow.card) ^ 3 :=
      density_tag_count hA hk hg hH rfl
    unfold densityJump at hT
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 * k) ^ 3 by positivity)
    linarith only [hT]
  let S₀ := Tlow \ P.image Prod.fst
  have big : H ≤ S₀.card ^ 3 := by
    have hu : Tlow.card ≤ S₀.card + P.card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
    by_contra! hl
    have ht : Tlow.card ^ 3 ≤ (2 * max S₀.card P.card) ^ 3 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at ht
    rcases le_total S₀.card P.card with h | h
    · rw [max_eq_right h] at ht; omega
    · rw [max_eq_left h] at ht; omega
  refine ⟨S₀, big, ?_, ?_⟩
  · intro s hs
    obtain ⟨hI, hsA⟩ := mem_filter.mp (mem_sdiff.mp hs).1
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    exact ⟨hsA, h1, h2⟩
  · intro s hs s' hs' hss'
    obtain ⟨hsT, hsnot⟩ := mem_sdiff.mp hs
    have hs'T := (mem_sdiff.mp hs').1
    by_contra! hlt
    exact hsnot (mem_image.mpr ⟨(s, s'),
      mem_filter.mpr ⟨mem_product.mpr ⟨hsT, hs'T⟩, hss', by dsimp; omega⟩, rfl⟩)

/-- Helper: if two translates of a block inside `A` above `max v w` overlap, then `v = w`. -/
private theorem overlap_nonempty_eq_of_mem {A : Set ℕ} {T U : Finset ℕ} {v w : ℕ}
    (hA : NtupleCondition A 3)
    (hTU : ∀ a ∈ T ∪ U, a ∈ A)
    (hvA : v ∈ A) (hwA : w ∈ A)
    (hvlt : ∀ a ∈ T ∪ U, v < a) (hwlt : ∀ a ∈ T ∪ U, w < a)
    (hne : (translates T U v ∩ translates T U w).Nonempty) : v = w := by
  classical
  by_contra hvw
  let W := T ∪ U ∪ {v, w}
  have hWclean : Clean W := ntuple_clean hA fun a ha ↦ by
    simp only [W, mem_union, mem_insert, mem_singleton] at ha
    rcases ha with h | rfl | rfl
    · exact hTU a (mem_union.mpr h)
    · exact hvA
    · exact hwA
  have hTW : T ⊆ W := (subset_union_left (s₂ := U)).trans (subset_union_left (s₂ := {v, w}))
  have hUW : U ⊆ W := (subset_union_right (s₁ := T)).trans (subset_union_left (s₂ := {v, w}))
  have hvW : v ∈ W \ (T ∪ U) := mem_sdiff.mpr ⟨by simp [W], fun h ↦ (hvlt v h).false⟩
  have hwW : w ∈ W \ (T ∪ U) := mem_sdiff.mpr ⟨by simp [W], fun h ↦ (hwlt w h).false⟩
  have hdisj := hWclean.disjoint_shifts hTW hUW hvW hwW hvw
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hq1, hq2⟩ := mem_inter.mp hq
  exact disjoint_left.mp hdisj hq1 hq2

/-- **Repeated shifts with bounded error from positive lower density.**
For any target count `K ≥ 1`, explicit `q, L, H₀` depending only on `(k, K)` ensure that
every scale `H ≥ H₀` produces two distinct elements `s₁, s₂ ∈ A ∩ (H, densityJump k * H]`,
a positive shift error `1 ≤ e < L` with `s₁ + e ∉ A`, and at least `K` pairwise disjoint
critical-size blocks above `max s₁ s₂ + L` where translates by `s₁ + e` and `s₂` overlap
in at least `r_i / q` points. -/
theorem density_rich_shift_error {A : Set ℕ} {k K : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) (hK : 1 ≤ K) :
    let q := densityQ k
    let M := 4 * q * K
    let L := 2 * q * (20 * k) ^ (M + 1)
    let H₀ := max ((6 * k) ^ 3 * L ^ 2) ((4 * q) ^ 3)
    ∀ H : ℕ, H₀ ≤ H →
      ∃ (s₁ s₂ e : ℕ) (J : Finset ℕ) (T U : ℕ → Finset ℕ) (r X : ℕ → ℕ),
        s₁ ∈ A ∧ s₂ ∈ A ∧ H < s₁ ∧ H < s₂ ∧
        s₁ ≤ densityJump k * H ∧ s₂ ≤ densityJump k * H ∧ s₁ ≠ s₂ ∧
        1 ≤ e ∧ e < L ∧ s₁ + e ∉ A ∧ K ≤ J.card ∧
        (J : Set ℕ).PairwiseDisjoint (fun i ↦ T i ∪ U i) ∧
        ∀ i ∈ J,
          Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧
          12 * X i ≤ q * (r i) ^ 3 ∧
          (∀ a ∈ T i ∪ U i, a ∈ A ∧ max s₁ s₂ + L < a) ∧
          r i ≤ q * (translates (T i) (U i) (s₁ + e) ∩ translates (T i) (U i) s₂).card := by
  classical
  intro q M L H₀ H hH
  have hq_pos : 0 < q := densityQ_pos hk
  have hjump_pos : 1 ≤ densityJump k := densityJump_pos hk
  have hL_ge2 : 2 ≤ L := by
    have hp : 1 ≤ (20 * k) ^ (M + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp [L]
    nlinarith only [hq_pos, hp]
  have hH_L : (6 * k) ^ 3 * L ^ 2 ≤ H := (le_max_left ..).trans hH
  have hH_q : (4 * q) ^ 3 ≤ H := (le_max_right ..).trans hH
  have hH_pos : 0 < H := (pow_pos (by omega : 0 < 4 * q) 3).trans_le hH_q
  obtain ⟨S₀, hS₀_mass, hS₀_mem, hS₀_sep⟩ := density_separated_low hA hk hg hH_pos hH_L
  have hS₀_ge : 4 * q ≤ S₀.card :=
    (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hH_q.trans hS₀_mass)
  have hS₀_ne : S₀.Nonempty := card_pos.mp (by omega)
  let V : Finset ℕ := S₀.biUnion fun s ↦ Ico s (s + L)
  have hIco_disj : (S₀ : Set ℕ).PairwiseDisjoint fun s ↦ Ico s (s + L) := by
    intro s hs s' hs' hne
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    have h1 := mem_Ico.mp hv
    have h2 := mem_Ico.mp hv'
    rcases lt_or_gt_of_ne hne with lt | gt
    · have := hS₀_sep s hs s' hs' lt; omega
    · have := hS₀_sep s' hs' s hs gt; omega
  have hV_card : V.card = S₀.card * L := by
    dsimp [V]
    rw [card_biUnion hIco_disj]
    calc
      ∑ s ∈ S₀, (Ico s (s + L)).card = ∑ _ ∈ S₀, L :=
        sum_congr rfl fun s _ ↦ by rw [Nat.card_Ico]; omega
      _ = S₀.card * L := by simp
  have hV_ne : V.Nonempty := card_pos.mp (by rw [hV_card]; exact Nat.mul_pos (by omega) (by omega))
  let f : ℕ → ℕ := fun v ↦
    if h : ∃ s ∈ S₀, s ≤ v ∧ v < s + L then Classical.choose h else 0
  have hf_spec : ∀ v ∈ V, f v ∈ S₀ ∧ f v ≤ v ∧ v < f v + L := by
    intro v hv
    obtain ⟨s, hs, hI⟩ := mem_biUnion.mp hv
    have hex : ∃ t ∈ S₀, t ≤ v ∧ v < t + L := ⟨s, hs, (mem_Ico.mp hI).1, (mem_Ico.mp hI).2⟩
    simpa [f, dite_eq_left hex] using Classical.choose_spec hex
  have hf_uniq : ∀ v ∈ V, ∀ s ∈ S₀, s ≤ v ∧ v < s + L → f v = s := by
    intro v hv s hs hsv
    obtain ⟨hfs, hfv1, hfv2⟩ := hf_spec v hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with lt | gt
    · have := hS₀_sep (f v) hfs s hs lt; omega
    · have := hS₀_sep s hs (f v) hfs gt; omega
  have hsmall : ∀ v ∈ V, 4 * q * (V.filter fun w ↦ f v = f w).card ≤ V.card := by
    intro v hv
    have hsub : V.filter (fun w ↦ f v = f w) ⊆ Ico (f v) (f v + L) := by
      intro w hw
      obtain ⟨hwV, he⟩ := mem_filter.mp hw
      obtain ⟨_, h1, h2⟩ := hf_spec w hwV
      rw [← he] at h1 h2
      exact mem_Ico.mpr ⟨h1, h2⟩
    have hc : (V.filter fun w ↦ f v = f w).card ≤ L :=
      (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    rw [hV_card]
    exact (Nat.mul_le_mul_left (4 * q) hc).trans (Nat.mul_le_mul_right L hS₀_ge)
  let U₀ := densityJump k * H + L
  have hL_le_H : L ≤ H := by
    calc
      L ≤ L ^ 2 := by nlinarith only [hL_ge2]
      _ ≤ (6 * k) ^ 3 * L ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ H := hH_L
  have hU₀_le : U₀ ≤ 2 * densityJump k * H := by
    have hH_le : H ≤ densityJump k * H := Nat.le_mul_of_pos_left H hjump_pos
    calc
      U₀ = densityJump k * H + L := rfl
      _ ≤ densityJump k * H + densityJump k * H :=
        Nat.add_le_add_left (hL_le_H.trans hH_le) _
      _ = 2 * densityJump k * H := by ring
  let u (i : ℕ) := U₀ * densityJump k ^ i
  let X (i : ℕ) := densityJump k * u i + 1
  have hu_pos (i : ℕ) : 0 < u i := by
    dsimp [u, U₀]
    exact Nat.mul_pos (by omega) (pow_pos hjump_pos i)
  have hblock_exists (i : ℕ) :
      ∃ (Ti Ui : Finset ℕ) (ri : ℕ),
        Seeds Ti Ui ri (X i) ∧ 0 < ri ∧ 12 * X i ≤ q * ri ^ 3 ∧
        ∀ a ∈ Ti ∪ Ui, a ∈ A ∧ u i < a ∧ a ≤ densityJump k * u i :=
    density_block_seeds hA hk hg (hu_pos i)
  choose T U r hblock using hblock_exists
  have hI_ne : (range M).Nonempty := by
    simp only [nonempty_range_iff]
    dsimp [M]
    positivity
  have hL_cube : 8 * q ^ 2 * densityJump k ^ (M + 1) ≤ L ^ 3 := by
    have hpow : densityJump k ^ (M + 1) = ((20 * k) ^ (M + 1)) ^ 3 := by
      unfold densityJump
      rw [← pow_mul, ← pow_mul, mul_comm 3 (M + 1)]
    calc
      8 * q ^ 2 * densityJump k ^ (M + 1)
          ≤ 8 * q ^ 3 * densityJump k ^ (M + 1) := by
            have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq_pos (by decide)
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 this)
      _ = (2 * q * (20 * k) ^ (M + 1)) ^ 3 := by rw [hpow]; ring
      _ = L ^ 3 := rfl
  have hV_sub (i : ℕ) : V ⊆ range (X i) := by
    intro v hv
    obtain ⟨hfs, _, hfv2⟩ := hf_spec v hv
    have hs_ub := (hS₀_mem (f v) hfs).2.2
    have hU₀_le_u : U₀ ≤ u i := Nat.le_mul_of_pos_right U₀ (pow_pos hjump_pos i)
    have hu_le_du : u i ≤ densityJump k * u i := Nat.le_mul_of_pos_left _ hjump_pos
    exact mem_range.mpr (by dsimp [X]; omega)
  have hblocks_hyp : ∀ i ∈ range M,
      Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧ V ⊆ range (X i) ∧
      6 * X i ≤ V.card * (r i) ^ 2 ∧ 12 * X i ≤ q * (r i) ^ 3 := by
    intro i hi
    obtain ⟨hs, hr, hqr, _⟩ := hblock i
    have hi_le : i + 1 ≤ M := mem_range.mp hi
    have hpow_le : densityJump k ^ (i + 1) ≤ densityJump k ^ M :=
      Nat.pow_le_pow_right hjump_pos hi_le
    have hdu_pos : 1 ≤ densityJump k * u i := Nat.mul_pos hjump_pos (hu_pos i)
    have hX_ub : X i ≤ 4 * densityJump k ^ (M + 1) * H := by
      calc
        X i ≤ 2 * (densityJump k * u i) := by dsimp [X]; omega
        _ = 2 * U₀ * densityJump k ^ (i + 1) := by dsimp [u]; rw [pow_succ]; ring
        _ ≤ 2 * (2 * densityJump k * H) * densityJump k ^ M :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hU₀_le) hpow_le
        _ = 4 * densityJump k ^ (M + 1) * H := by rw [pow_succ]; ring
    have hvol_cube : 2 * q ^ 2 * X i ≤ V.card ^ 3 := by
      calc
        2 * q ^ 2 * X i ≤ 2 * q ^ 2 * (4 * densityJump k ^ (M + 1) * H) :=
          Nat.mul_le_mul_left _ hX_ub
        _ = 8 * q ^ 2 * densityJump k ^ (M + 1) * H := by ring
        _ ≤ L ^ 3 * H := Nat.mul_le_mul_right H hL_cube
        _ ≤ L ^ 3 * S₀.card ^ 3 := Nat.mul_le_mul_left _ hS₀_mass
        _ = V.card ^ 3 := by rw [hV_card]; ring
    exact ⟨hs, hr, hV_sub i, volume_from_cube hq_pos hqr hvol_cube, hqr⟩
  obtain ⟨v, hv, w, hw, hfvne, hrich⟩ :=
    rich_between hI_ne hV_ne T U r X hq_pos hblocks_hyp f hsmall
  let J := (range M).filter fun i ↦
    v ≠ w ∧ r i ≤ q * (translates (T i) (U i) v ∩ translates (T i) (U i) w).card
  have hsum_eq : ∑ i ∈ range M, richShift (T i) (U i) (r i) q (v, w) = J.card := by
    dsimp [richShift, J]
    rw [sum_boole, Nat.cast_id]
  have hJ_card : K ≤ J.card := by
    rw [hsum_eq, card_range] at hrich
    dsimp [M] at hrich
    nlinarith only [hrich, hq_pos]
  have hJ_disj : (J : Set ℕ).PairwiseDisjoint fun i ↦ T i ∪ U i := by
    intro i _ j _ hne
    rw [Function.onFun, disjoint_left]
    intro a hai haj
    have hi_bd := (hblock i).2.2.2 a hai
    have hj_bd := (hblock j).2.2.2 a haj
    rcases lt_or_gt_of_ne hne with lt | gt
    · have hp : densityJump k ^ (i + 1) ≤ densityJump k ^ j :=
        Nat.pow_le_pow_right hjump_pos (by omega)
      have hub : densityJump k * u i ≤ u j := by
        dsimp [u]
        calc
          densityJump k * (U₀ * densityJump k ^ i) = U₀ * densityJump k ^ (i + 1) := by
            rw [pow_succ]; ring
          _ ≤ U₀ * densityJump k ^ j := Nat.mul_le_mul_left U₀ hp
      omega
    · have hp : densityJump k ^ (j + 1) ≤ densityJump k ^ i :=
        Nat.pow_le_pow_right hjump_pos (by omega)
      have hub : densityJump k * u j ≤ u i := by
        dsimp [u]
        calc
          densityJump k * (U₀ * densityJump k ^ j) = U₀ * densityJump k ^ (j + 1) := by
            rw [pow_succ]; ring
          _ ≤ U₀ * densityJump k ^ i := Nat.mul_le_mul_left U₀ hp
      omega
  obtain ⟨hfs, hfv1, hfv2⟩ := hf_spec v hv
  obtain ⟨hft, hfw1, hfw2⟩ := hf_spec w hw
  have hs_mem := hS₀_mem (f v) hfs
  have ht_mem := hS₀_mem (f w) hft
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < J.card)
  have hi₀_rich := (mem_filter.mp hi₀).2.2
  have hi₀_hr : 0 < r i₀ := (hblock i₀).2.1
  have hne_vw : (translates (T i₀) (U i₀) v ∩ translates (T i₀) (U i₀) w).Nonempty := by
    apply card_pos.mp
    nlinarith only [hi₀_rich, hi₀_hr]
  let a := v - f v
  let b := w - f w
  have ha_lt : a < L := by omega
  have hb_lt : b < L := by omega
  have hU₀_le_u (i : ℕ) : U₀ ≤ u i := Nat.le_mul_of_pos_right U₀ (pow_pos hjump_pos i)
  have hab_ne : a ≠ b := by
    intro heq
    have hcard_eq : (translates (T i₀) (U i₀) (f v) ∩ translates (T i₀) (U i₀) (f w)).card =
        (translates (T i₀) (U i₀) v ∩ translates (T i₀) (U i₀) w).card :=
      translates_inter_eq_of_add (T i₀) (U i₀) (d := a) (by omega) (by omega)
    have hne_st : (translates (T i₀) (U i₀) (f v) ∩ translates (T i₀) (U i₀) (f w)).Nonempty :=
      card_pos.mp (hcard_eq.symm ▸ card_pos.mpr hne_vw)
    have hbd := (hblock i₀).2.2.2
    have hst := overlap_nonempty_eq_of_mem hA (fun x hx ↦ (hbd x hx).1)
      hs_mem.1 ht_mem.1
      (fun x hx ↦ by have := (hbd x hx).2.1; have := hU₀_le_u i₀; dsimp [U₀] at this; omega)
      (fun x hx ↦ by have := (hbd x hx).2.1; have := hU₀_le_u i₀; dsimp [U₀] at this; omega)
      hne_st
    exact hfvne hst
  rcases lt_or_gt_of_ne hab_ne with hba | hab
  · -- b < a: swap roles so s₁ = f w, s₂ = f v? No, v - w = (f v + (a-b)) - f w, so s₁ = f v, s₂ = f w
    -- Wait: hba is a < b! Then w = f w + (b - a) + a, v = f v + a, so s₁ = f w, s₂ = f v, e = b - a.
    let e := b - a
    have hcard_trans : ∀ i ∈ J,
        (translates (T i) (U i) (f w + e) ∩ translates (T i) (U i) (f v)).card =
        (translates (T i) (U i) v ∩ translates (T i) (U i) w).card := by
      intro i _
      rw [inter_comm (translates (T i) (U i) v)]
      exact translates_inter_eq_of_add (T i) (U i) (d := a) (by omega) (by omega)
    have hmiss : f w + e ∉ A := by
      intro hmem
      have hne_e : (translates (T i₀) (U i₀) (f w + e) ∩ translates (T i₀) (U i₀) (f v)).Nonempty :=
        card_pos.mp ((hcard_trans i₀ hi₀).symm ▸ card_pos.mpr hne_vw)
      have hbd := (hblock i₀).2.2.2
      have heq := overlap_nonempty_eq_of_mem hA (fun x hx ↦ (hbd x hx).1)
        hmem hs_mem.1
        (fun x hx ↦ by have := (hbd x hx).2.1; have := hU₀_le_u i₀; dsimp [U₀] at this; omega)
        (fun x hx ↦ by have := (hbd x hx).2.1; have := hU₀_le_u i₀; dsimp [U₀] at this; omega)
        hne_e
      rcases lt_or_gt_of_ne hfvne with lt | gt
      · have := hS₀_sep (f v) hfs (f w) hft lt; omega
      · have := hS₀_sep (f w) hft (f v) hfs gt; omega
    refine ⟨f w, f v, e, J, T, U, r, X,
      ht_mem.1, hs_mem.1, ht_mem.2.1, hs_mem.2.1, ht_mem.2.2, hs_mem.2.2, hfvne.symm,
      by omega, by omega, hmiss, hJ_card, hJ_disj, ?_⟩
    intro i hi
    obtain ⟨hsi, hri, hqri, hbdi⟩ := hblock i
    have hrichi := (mem_filter.mp hi).2.2
    refine ⟨hsi, hri, hqri, ?_, ?_⟩
    · intro x hx
      have := (hbdi x hx).2.1
      have := hU₀_le_u i
      dsimp [U₀] at this
      exact ⟨(hbdi x hx).1, by omega⟩
    · rwa [hcard_trans i hi]
  · -- b < a: v = (f v + (a - b)) + b, w = f w + b, so s₁ = f v, s₂ = f w, e = a - b.
    let e := a - b
    have hcard_trans : ∀ i ∈ J,
        (translates (T i) (U i) (f v + e) ∩ translates (T i) (U i) (f w)).card =
        (translates (T i) (U i) v ∩ translates (T i) (U i) w).card := by
      intro i _
      exact translates_inter_eq_of_add (T i) (U i) (d := b) (by omega) (by omega)
    have hmiss : f v + e ∉ A := by
      intro hmem
      have hne_e : (translates (T i₀) (U i₀) (f v + e) ∩ translates (T i₀) (U i₀) (f w)).Nonempty :=
        card_pos.mp ((hcard_trans i₀ hi₀).symm ▸ card_pos.mpr hne_vw)
      have hbd := (hblock i₀).2.2.2
      have heq := overlap_nonempty_eq_of_mem hA (fun x hx ↦ (hbd x hx).1)
        hmem ht_mem.1
        (fun x hx ↦ by have := (hbd x hx).2.1; have := hU₀_le_u i₀; dsimp [U₀] at this; omega)
        (fun x hx ↦ by have := (hbd x hx).2.1; have := hU₀_le_u i₀; dsimp [U₀] at this; omega)
        hne_e
      rcases lt_or_gt_of_ne hfvne with lt | gt
      · have := hS₀_sep (f v) hfs (f w) hft lt; omega
      · have := hS₀_sep (f w) hft (f v) hfs gt; omega
    refine ⟨f v, f w, e, J, T, U, r, X,
      hs_mem.1, ht_mem.1, hs_mem.2.1, ht_mem.2.1, hs_mem.2.2, ht_mem.2.2, hfvne,
      by omega, by omega, hmiss, hJ_card, hJ_disj, ?_⟩
    intro i hi
    obtain ⟨hsi, hri, hqri, hbdi⟩ := hblock i
    have hrichi := (mem_filter.mp hi).2.2
    refine ⟨hsi, hri, hqri, ?_, ?_⟩
    · intro x hx
      have := (hbdi x hx).2.1
      have := hU₀_le_u i
      dsimp [U₀] at this
      exact ⟨(hbdi x hx).1, by omega⟩
    · rwa [hcard_trans i hi]

/-- **One fixed positive error `e` recurs at arbitrarily large scales** with `K`
pairwise disjoint critical-size blocks above each pair `(s₁, s₂)`. -/
theorem fixed_error_all_scales {A : Set ℕ} {k K : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) (hK : 1 ≤ K) :
    let q := densityQ k
    let M := 4 * q * K
    let L := 2 * q * (20 * k) ^ (M + 1)
    ∃ e : ℕ, 1 ≤ e ∧ e < L ∧ ∀ N₀ : ℕ,
      ∃ (H s₁ s₂ : ℕ) (J : Finset ℕ) (T U : ℕ → Finset ℕ) (r X : ℕ → ℕ),
        N₀ ≤ H ∧
        s₁ ∈ A ∧ s₂ ∈ A ∧ H < s₁ ∧ H < s₂ ∧
        s₁ ≤ densityJump k * H ∧ s₂ ≤ densityJump k * H ∧ s₁ ≠ s₂ ∧
        s₁ + e ∉ A ∧ K ≤ J.card ∧
        (J : Set ℕ).PairwiseDisjoint (fun i ↦ T i ∪ U i) ∧
        ∀ i ∈ J,
          Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧
          12 * X i ≤ q * (r i) ^ 3 ∧
          (∀ a ∈ T i ∪ U i, a ∈ A ∧ max s₁ s₂ + L < a) ∧
          r i ≤ q * (translates (T i) (U i) (s₁ + e) ∩ translates (T i) (U i) s₂).card := by
  intro q M L
  let H₀ := max ((6 * k) ^ 3 * L ^ 2) ((4 * q) ^ 3)
  by_contra! hbad
  have hpick : ∀ e ∈ Ico 1 L, ∃ N₀ : ℕ, ∀ (H s₁ s₂ : ℕ) (J : Finset ℕ)
      (T U : ℕ → Finset ℕ) (r X : ℕ → ℕ),
      N₀ ≤ H → s₁ ∈ A → s₂ ∈ A → H < s₁ → H < s₂ →
      s₁ ≤ densityJump k * H → s₂ ≤ densityJump k * H → s₁ ≠ s₂ →
      s₁ + e ∉ A → K ≤ J.card →
      (J : Set ℕ).PairwiseDisjoint (fun i ↦ T i ∪ U i) →
      ∃ i ∈ J,
        Seeds (T i) (U i) (r i) (X i) → 0 < r i → 12 * X i ≤ q * (r i) ^ 3 →
        (∀ a ∈ T i ∪ U i, a ∈ A ∧ max s₁ s₂ + L < a) →
        q * (translates (T i) (U i) (s₁ + e) ∩ translates (T i) (U i) s₂).card < r i := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_Ico.mp he
    exact hbad e h1 h2
  choose! N hN using hpick
  let Hbig := max H₀ ((Ico 1 L).sup N)
  obtain ⟨s₁, s₂, e, J, T, U, r, X,
    hs1A, hs2A, hs1H, hs2H, hs1U, hs2U, hsne, he1, he2, hmiss, hJcard, hJdisj, hJall⟩ :=
    density_rich_shift_error hA hk hg hK Hbig (le_max_left ..)
  have heI : e ∈ Ico 1 L := mem_Ico.mpr ⟨he1, he2⟩
  have hNH : N e ≤ Hbig := (le_sup (f := N) heI).trans (le_max_right ..)
  obtain ⟨i, hi, hnot⟩ :=
    hN e heI Hbig s₁ s₂ J T U r X hNH hs1A hs2A hs1H hs2H hs1U hs2U hsne hmiss hJcard hJdisj
  obtain ⟨hs, hr, hqr, hbd, hrich⟩ := hJall i hi
  exact (hnot hs hr hqr hbd).not_ge hrich

/-- **Common rich missing difference from `common_rich_shift` and `A(N)`.**
For any `K ≥ 1` and large `H`, there is a single shift `1 ≤ d < H` that is missing from
`A - A` on `[0, H]` and simultaneously yields `r_i / q` overlaps of `T_i + U_i` and
`T_i + U_i + d` in at least `K` pairwise disjoint critical-size blocks above `H`. -/
theorem common_rich_shift_log_blocks {A : Set ℕ} {k K H : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hlarge : 4 * (densityQ k) ^ 2 * densityJump k ^ (2 * densityQ k * K) ≤ H ^ 2) :
    let q := densityQ k
    ∃ (d : ℕ) (J : Finset ℕ) (T U : ℕ → Finset ℕ) (r X : ℕ → ℕ),
      1 ≤ d ∧ d < H ∧ K ≤ J.card ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≤ H → b ≤ H → a + d ≠ b) ∧
      (J : Set ℕ).PairwiseDisjoint (fun i ↦ T i ∪ U i) ∧
      ∀ i ∈ J,
        Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧
        12 * X i ≤ q * (r i) ^ 3 ∧
        (∀ a ∈ T i ∪ U i, a ∈ A ∧ H < a) ∧
        r i ≤ q * (translates (T i) (U i) d ∩ translates (T i) (U i) 0).card := by
  classical
  intro q
  let M := 2 * q * K
  have hq_pos : 0 < q := densityQ_pos hk
  have hjump_pos : 1 ≤ densityJump k := densityJump_pos hk
  let u (i : ℕ) := H * densityJump k ^ i
  let X (i : ℕ) := densityJump k * u i + 1
  have hu_pos (i : ℕ) : 0 < u i := Nat.mul_pos hH (pow_pos hjump_pos i)
  have hblock_exists (i : ℕ) :
      ∃ (Ti Ui : Finset ℕ) (ri : ℕ),
        Seeds Ti Ui ri (X i) ∧ 0 < ri ∧ 12 * X i ≤ q * ri ^ 3 ∧
        ∀ a ∈ Ti ∪ Ui, a ∈ A ∧ u i < a ∧ a ≤ densityJump k * u i :=
    density_block_seeds hA hk hg (hu_pos i)
  choose T U r hblock using hblock_exists
  let V := range H
  have hI_ne : (range M).Nonempty := by simp only [nonempty_range_iff]; dsimp [M]; positivity
  have hV_ne : V.Nonempty := by simp only [V, nonempty_range_iff]; omega
  have hblocks_hyp : ∀ i ∈ range M,
      Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧ V ⊆ range (X i) ∧
      6 * X i ≤ V.card * (r i) ^ 2 ∧ 12 * X i ≤ q * (r i) ^ 3 := by
    intro i hi
    obtain ⟨hs, hr, hqr, _⟩ := hblock i
    have hH_le_u : H ≤ u i := Nat.le_mul_of_pos_right H (pow_pos hjump_pos i)
    have hu_le_du : u i ≤ densityJump k * u i := Nat.le_mul_of_pos_left _ hjump_pos
    have hV_sub : V ⊆ range (X i) := fun v hv ↦
      mem_range.mpr (by have := mem_range.mp hv; dsimp [X]; omega)
    have hpow_le : densityJump k ^ (i + 1) ≤ densityJump k ^ M :=
      Nat.pow_le_pow_right hjump_pos (mem_range.mp hi)
    have hdu_pos : 1 ≤ densityJump k * u i := Nat.mul_pos hjump_pos (hu_pos i)
    have hX_ub : X i ≤ 2 * H * densityJump k ^ M := by
      calc
        X i ≤ 2 * (densityJump k * u i) := by dsimp [X]; omega
        _ = 2 * H * densityJump k ^ (i + 1) := by dsimp [u]; rw [pow_succ]; ring
        _ ≤ 2 * H * densityJump k ^ M := Nat.mul_le_mul_left (2 * H) hpow_le
    have hvol_cube : 2 * q ^ 2 * X i ≤ V.card ^ 3 := by
      rw [card_range]
      calc
        2 * q ^ 2 * X i ≤ 2 * q ^ 2 * (2 * H * densityJump k ^ M) :=
          Nat.mul_le_mul_left _ hX_ub
        _ = 4 * q ^ 2 * densityJump k ^ M * H := by ring
        _ ≤ H ^ 2 * H := Nat.mul_le_mul_right H hlarge
        _ = H ^ 3 := by ring
    exact ⟨hs, hr, hV_sub, volume_from_cube hq_pos hqr hvol_cube, hqr⟩
  obtain ⟨⟨v, w⟩, hvw_mem, hne, hrich⟩ :=
    common_rich_shift hI_ne hV_ne T U r X hq_pos hblocks_hyp
  obtain ⟨hv, hw⟩ := mem_product.mp hvw_mem
  have hv_lt : v < H := mem_range.mp hv
  have hw_lt : w < H := mem_range.mp hw
  dsimp at hne
  let J := (range M).filter fun i ↦
    v ≠ w ∧ r i ≤ q * (translates (T i) (U i) v ∩ translates (T i) (U i) w).card
  have hsum_eq : ∑ i ∈ range M, richShift (T i) (U i) (r i) q (v, w) = J.card := by
    dsimp [richShift, J]
    rw [sum_boole, Nat.cast_id]
  have hJ_card : K ≤ J.card := by
    rw [hsum_eq, card_range] at hrich
    dsimp [M] at hrich
    nlinarith only [hrich, hq_pos]
  have hJ_disj : (J : Set ℕ).PairwiseDisjoint fun i ↦ T i ∪ U i := by
    intro i _ j _ hne_ij
    rw [Function.onFun, disjoint_left]
    intro a hai haj
    have hi_bd := (hblock i).2.2.2 a hai
    have hj_bd := (hblock j).2.2.2 a haj
    rcases lt_or_gt_of_ne hne_ij with lt | gt
    · have hp : densityJump k ^ (i + 1) ≤ densityJump k ^ j :=
        Nat.pow_le_pow_right hjump_pos (by omega)
      have hub : densityJump k * u i ≤ u j := by
        dsimp [u]
        calc
          densityJump k * (H * densityJump k ^ i) = H * densityJump k ^ (i + 1) := by
            rw [pow_succ]; ring
          _ ≤ H * densityJump k ^ j := Nat.mul_le_mul_left H hp
      omega
    · have hp : densityJump k ^ (j + 1) ≤ densityJump k ^ i :=
        Nat.pow_le_pow_right hjump_pos (by omega)
      have hub : densityJump k * u j ≤ u i := by
        dsimp [u]
        calc
          densityJump k * (H * densityJump k ^ j) = H * densityJump k ^ (j + 1) := by
            rw [pow_succ]; ring
          _ ≤ H * densityJump k ^ i := Nat.mul_le_mul_left H hp
      omega
  have hnorm : ∃ d : ℕ, 1 ≤ d ∧ d < H ∧ ∀ i ∈ J,
      (translates (T i) (U i) d ∩ translates (T i) (U i) 0).card =
      (translates (T i) (U i) v ∩ translates (T i) (U i) w).card := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · refine ⟨w - v, by omega, by omega, fun i _ ↦ ?_⟩
      rw [inter_comm (translates (T i) (U i) v)]
      exact translates_inter_eq_of_add (T i) (U i) (d := v) (by omega) (by omega)
    · refine ⟨v - w, by omega, by omega, fun i _ ↦ ?_⟩
      exact translates_inter_eq_of_add (T i) (U i) (d := w) (by omega) (by omega)
  obtain ⟨d, hd1, hd2, hd_card⟩ := hnorm
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < J.card)
  have hmiss : ∀ a ∈ A, ∀ b ∈ A, a ≤ H → b ≤ H → a + d ≠ b := by
    intro a ha b hb haH hbH hab
    have hrichi := (mem_filter.mp hi₀).2.2
    have hri := (hblock i₀).2.1
    have hc_pos : 0 < (translates (T i₀) (U i₀) b ∩ translates (T i₀) (U i₀) a).card := by
      have h1 : (translates (T i₀) (U i₀) d ∩ translates (T i₀) (U i₀) 0).card =
          (translates (T i₀) (U i₀) b ∩ translates (T i₀) (U i₀) a).card :=
        translates_inter_eq_of_add (T i₀) (U i₀) (d := a) (by omega) (by omega)
      rw [← h1, hd_card i₀ hi₀]
      nlinarith only [hrichi, hri]
    have hbd := (hblock i₀).2.2.2
    have hH_le_u : H ≤ u i₀ := Nat.le_mul_of_pos_right H (pow_pos hjump_pos i₀)
    have heq := overlap_nonempty_eq_of_mem hA (fun x hx ↦ (hbd x hx).1)
      hb ha
      (fun x hx ↦ by have := (hbd x hx).2.1; omega)
      (fun x hx ↦ by have := (hbd x hx).2.1; omega)
      (card_pos.mp hc_pos)
    omega
  refine ⟨d, J, T, U, r, X, hd1, hd2, hJ_card, hmiss, hJ_disj, ?_⟩
  intro i hi
  obtain ⟨hsi, hri, hqri, hbdi⟩ := hblock i
  have hH_le_u : H ≤ u i := Nat.le_mul_of_pos_right H (pow_pos hjump_pos i)
  refine ⟨hsi, hri, hqri, fun a ha ↦ ⟨(hbdi a ha).1, by have := (hbdi a ha).2.1; omega⟩, ?_⟩
  rw [hd_card i hi]
  exact (mem_filter.mp hi).2.2

#print axioms density_rich_shift_error
#print axioms fixed_error_all_scales
#print axioms common_rich_shift_log_blocks
end Erdos41
