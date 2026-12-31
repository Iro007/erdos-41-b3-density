module

public import Erdos41.ClusterBounds
public import Erdos41.Clusters
public import Erdos41.DensityShifts

/-! Crossing the density barrier via `D₄` holes:
for any positive-density `B₃` set, `D₄(A ∩ [1, H])` has positive density in `[1, H)`,
while `Clusters.lean` forces `Ω(m n^(1/3))` distinct differences of size `< d`
(and clusters of size `> m` in width `2d`) lying completely outside `D₄(A ∩ [1, n - 1])`. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset
open scoped Classical

/-- `h` is represented as `a + b - c - d` in `S`, written without subtraction. -/
def InD4 (S : Set ℕ) (h : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a + b = c + d + h

/-- Any positive difference between two elements of `A \ L` misses `D₄(L)`. -/
theorem disjoint_diff_not_inD4 {A L : Set ℕ} (hA : NtupleCondition A 3) (hLA : L ⊆ A)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) (hxL : x ∉ L) (hyL : y ∉ L) :
    ¬ InD4 L (y - x) := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, he⟩
  have hm : ({x, a, b} : Multiset ℕ) = {y, c, d} := by
    apply hA
    · simpa using And.intro hx (And.intro (hLA ha) (hLA hb))
    · simpa using And.intro hy (And.intro (hLA hc) (hLA hd))
    · simp
    · simp
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
  have hx_mem : x ∈ ({y, c, d} : Multiset ℕ) :=
    hm ▸ (by simp : x ∈ ({x, a, b} : Multiset ℕ))
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl | rfl
  · exact hxy.false
  · exact hxL hc
  · exact hxL hd

private theorem volume_from_cube_holes {q X Vcard r : ℕ} (hq : 0 < q)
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

/-- **Positive density of `D₄(A ∩ [1, H])`.**
Using `density_block_seeds` and `Seeds.many_hot`, a positive-density `B₃` set
fills at least a positive constant fraction (depending only on `k`) of `[1, H)`
with elements of `D₄(A ∩ [1, H])`. -/
theorem d4_positive_density_at_scale {A : Set ℕ} {k H : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3)
    (hH1 : 2 * densityJump k ≤ H) (hH2 : 8 * densityQ k ≤ H) :
    H ≤ 8 * densityQ k *
      (1 + 2 * ((Ico 1 H).filter fun d ↦ InD4 (A ∩ Set.Icc 1 H) d).card) := by
  classical
  let u := H / (2 * densityJump k)
  have hjump_pos : 1 ≤ densityJump k := by unfold densityJump; exact Nat.one_le_pow _ _ (by omega)
  have hq_pos : 0 < densityQ k := by
    unfold densityQ; exact Nat.mul_pos (by decide) (pow_pos (by omega) 3)
  have hu_pos : 0 < u := Nat.div_pos hH1 (by omega)
  let v := densityJump k * u
  let X := v + 1
  have h2v_le : 2 * v ≤ H := by
    calc
      2 * v = (2 * densityJump k) * (H / (2 * densityJump k)) := by dsimp [v, u]; ring
      _ ≤ H := Nat.mul_div_le H (2 * densityJump k)
  have hv_pos : 1 ≤ v := Nat.mul_pos hjump_pos hu_pos
  have hX_le_H : X ≤ H := by dsimp [X]; omega
  have hH_le_4X : H ≤ 4 * X := by
    have hlt : H < (2 * densityJump k) * (u + 1) := by
      have h1 := Nat.div_add_mod H (2 * densityJump k)
      have h2 := Nat.mod_lt H (by omega : 0 < 2 * densityJump k)
      have h3 : (2 * densityJump k) * (u + 1) = (2 * densityJump k) * u + 2 * densityJump k := by ring
      dsimp [u] at h3 ⊢
      omega
    have hle : (2 * densityJump k) * (u + 1) ≤ 4 * v := by
      dsimp [v]; nlinarith only [hu_pos, hjump_pos]
    dsimp [X]; omega
  obtain ⟨T, U, r, hseeds, hr_pos, hqr, hTU⟩ := density_block_seeds hA hk hg hu_pos
  let q' := 2 * densityQ k
  let V := range X
  have hq_le_X : 2 * densityQ k ≤ X := by omega
  have hvol_cube : 2 * (densityQ k) ^ 2 * X ≤ V.card ^ 3 := by
    rw [card_range]
    have h1 : 2 * (densityQ k) ^ 2 ≤ X ^ 2 := by nlinarith only [hq_le_X, hq_pos]
    calc
      2 * (densityQ k) ^ 2 * X ≤ X ^ 2 * X := Nat.mul_le_mul_right X h1
      _ = X ^ 3 := by ring
  have hsize : 6 * X ≤ V.card * r ^ 2 := volume_from_cube_holes hq_pos hqr hvol_cube
  have hq' : 24 * X ≤ q' * r ^ 3 := by
    calc
      24 * X = 2 * (12 * X) := by ring
      _ ≤ 2 * (densityQ k * r ^ 3) := Nat.mul_le_mul_left 2 hqr
      _ = q' * r ^ 3 := by dsimp [q']; ring
  have hhot : X ≤ q' * (hot T U V q').card := by
    have h := hseeds.many_hot hr_pos (Subset.refl _) hsize hq'
    simpa [V, X, v] using h
  have hX_pos : 0 < X := by dsimp [X]; omega
  have hhot_ne : (hot T U V q').Nonempty := card_pos.mp (by nlinarith only [hhot, hX_pos])
  obtain ⟨v₀, hv₀⟩ := hhot_ne
  have hv₀_V : v₀ < X := mem_range.mp (mem_filter.mp hv₀).1
  have hdeg : X ≤ q' * (nbr T U V v₀).card := by
    simpa [V] using (mem_filter.mp hv₀).2
  let D := (Ico 1 H).filter fun d ↦ InD4 (A ∩ Set.Icc 1 H) d
  let g : ℕ → ℕ × Bool := fun w ↦ (if v₀ < w then w - v₀ else v₀ - w, decide (v₀ < w))
  have hmaps : Set.MapsTo g (↑((nbr T U V v₀).erase v₀) : Set ℕ)
      (↑(D ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
    intro w hw
    obtain ⟨hw_ne, hw_nbr⟩ := mem_erase.mp (mem_coe.mp hw)
    obtain ⟨hw_V, hnd⟩ := mem_filter.mp hw_nbr
    have hw_lt : w < X := mem_range.mp hw_V
    obtain ⟨p, hp⟩ := not_disjoint_iff_nonempty_inter.mp hnd
    obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
    obtain ⟨x₁, hx₁, y₁, hy₁, he₁⟩ := mem_translates.mp hp1
    obtain ⟨x₂, hx₂, y₂, hy₂, he₂⟩ := mem_translates.mp hp2
    have mem_seg (a : ℕ) (ha : a ∈ T ∪ U) : a ∈ A ∩ Set.Icc 1 H := by
      obtain ⟨haA, ha1, ha2⟩ := hTU a ha
      exact ⟨haA, ⟨by omega, by omega⟩⟩
    have hx₁' := mem_seg x₁ (mem_union_left U hx₁)
    have hy₁' := mem_seg y₁ (mem_union_right T hy₁)
    have hx₂' := mem_seg x₂ (mem_union_left U hx₂)
    have hy₂' := mem_seg y₂ (mem_union_right T hy₂)
    rw [mem_coe, mem_product]
    refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ?_, ?_⟩, mem_univ _⟩
    · dsimp [g]; split_ifs <;> omega
    · dsimp [g]
      split_ifs with hlt
      · exact ⟨x₁, hx₁', y₁, hy₁', x₂, hx₂', y₂, hy₂', by omega⟩
      · exact ⟨x₂, hx₂', y₂, hy₂', x₁, hx₁', y₁, hy₁', by omega⟩
  have hinj : Set.InjOn g (↑((nbr T U V v₀).erase v₀) : Set ℕ) := by
    intro w₁ hw₁ w₂ hw₂ he
    have hne₁ := (mem_erase.mp (mem_coe.mp hw₁)).1
    have hne₂ := (mem_erase.mp (mem_coe.mp hw₂)).1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [g] at h1 h2
    have hcmp : v₀ < w₁ ↔ v₀ < w₂ := by simpa using h2
    split_ifs at h1 <;> omega
  have hcard_erase : ((nbr T U V v₀).erase v₀).card ≤ 2 * D.card := by
    have h := card_le_card_of_injOn g hmaps hinj
    simpa [card_product, mul_comm] using h
  have hcard_nbr : (nbr T U V v₀).card ≤ 1 + 2 * D.card := by
    by_cases hmem : v₀ ∈ nbr T U V v₀
    · have := card_erase_add_one hmem; omega
    · rw [erase_eq_of_notMem hmem] at hcard_erase; omega
  calc
    H ≤ 4 * X := hH_le_4X
    _ ≤ 4 * (q' * (nbr T U V v₀).card) := Nat.mul_le_mul_left 4 hdeg
    _ ≤ 4 * (q' * (1 + 2 * D.card)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left q' hcard_nbr)
    _ = 8 * densityQ k * (1 + 2 * D.card) := by dsimp [q']; ring

/-- **Clusters force many `D₄` holes below scale `n`.**
Combining `clustered_packing` with `disjoint_diff_not_inD4`: for any positive-density `B₃`
set and any `m ≥ 1`, `r ≥ 2`, every `[H, L H]` contains a scale `n` where the missing
values of `D₄(A ∩ [1, n - 1])` in `[s, d)` have size `Ω_{C}(m n^(1/3))` (and there is
an explicit cluster `C₀` of size `> m` in a length-`2d` window above `n` all of whose
pairwise differences lie in `[s, 2d)` and miss `D₄(A ∩ [1, n - 1])`). -/
theorem cluster_forces_many_d4_holes {A : Set ℕ} {k : ℕ}
    (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k * (tally A N + 1)) ^ 3) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
    ∃ L : ℕ, 1 ≤ L ∧ ∀ H : ℕ, L ≤ H → ∃ n : ℕ, H ≤ n ∧ n ≤ L * H ∧
    ∀ s d : ℕ, (6 * k) ^ 3 * s ^ 2 ≤ n → n ^ 2 ≤ (r * d) ^ 3 →
      m ^ 3 * n ≤
        (4 * C * ((Ico s d).filter fun h ↦ ¬ InD4 (A ∩ Set.Icc 1 (n - 1)) h).card) ^ 3 ∧
      ∃ (C₀ : Finset ℕ) (b₀ : ℕ), m < C₀.card ∧
        (∀ a ∈ C₀, a ∈ A ∧ n ≤ a ∧ a < b₀ + d ∧ b₀ < a + d) ∧
        (∀ a ∈ C₀, ∀ c ∈ C₀, a < c →
          s ≤ c - a ∧ c - a < 2 * d ∧ ¬ InD4 (A ∩ Set.Icc 1 (n - 1)) (c - a)) := by
  classical
  obtain ⟨C, hC, hpack⟩ := clustered_packing hA hk hg
  refine ⟨C, hC, ?_⟩
  intro m r hm hr
  obtain ⟨L, hL, hscale⟩ := hpack m r hm (by omega)
  refine ⟨L, hL, ?_⟩
  intro H hH
  obtain ⟨n, hn, hn', hS_exists⟩ := hscale H hH
  refine ⟨n, hn, hn', ?_⟩
  intro s d hs hd
  obtain ⟨S, x, hmass, hmem, hsep, hfew⟩ := hS_exists s hs
  have hbad := hfew d hd
  let Bad := S.filter fun b ↦ (nearPoints S d b).card ≤ m
  let Good := S.filter fun b ↦ m < (nearPoints S d b).card
  have hpart : Good.card + Bad.card = S.card := by
    have hcomp : Bad = S.filter fun b ↦ ¬ m < (nearPoints S d b).card := by
      ext b; simp [Bad, not_lt]
    rw [hcomp]
    exact card_filter_add_card_filter_not (s := S) (fun b ↦ m < (nearPoints S d b).card)
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hz : S.card = 0 := by omega
    rw [hz] at hmass
    simp at hmass
    omega
  have hS_le_2Good : S.card ≤ 2 * Good.card := by
    have h2 : 2 * Bad.card ≤ r * Bad.card := Nat.mul_le_mul_right Bad.card hr
    change r * Bad.card < S.card at hbad
    omega
  have hGood_ne : Good.Nonempty := card_pos.mp (by omega)
  have hd_pos : 0 < d := by
    by_contra h0
    have hz : d = 0 := by omega
    simp [hz] at hd
    omega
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
    · dsimp only [f] at *
      by_cases hlt : b < c
      · simp only [ite_eq_left hlt]
        exact ⟨hlt, by omega⟩
      · simp only [ite_eq_right hlt]
        exact ⟨by omega, by omega⟩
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
  let Holes := (Ico s d).filter fun h ↦ ¬ InD4 (A ∩ Set.Icc 1 (n - 1)) h
  have hS_clean : Clean S := ntuple_clean hA fun a ha ↦ (hmem a ha).1
  have hmaps_p : Set.MapsTo (fun p : ℕ × ℕ ↦ p.2 - p.1)
      (↑Pairs : Set (ℕ × ℕ)) (↑Holes : Set ℕ) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hab_mem, hlt, hdiff⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨haS, hbS⟩ := mem_product.mp hab_mem
    obtain ⟨haA, _, _, ha_ge⟩ := hmem a haS
    obtain ⟨hbA, _, _, hb_ge⟩ := hmem b hbS
    rw [mem_coe]
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, hdiff⟩, ?_⟩
    · dsimp only; have := hsep a haS b hbS hlt; omega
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
    have hsum : a + b' = a' + b := by omega
    have hpair := hS_clean.pair haS hb'S ha'S hbS hsum
    have haa' : a = a' := hpair.resolve_right (by omega)
    exact Prod.ext haa' (by omega)
  have hPairs_le : Pairs.card ≤ Holes.card := card_le_card_of_injOn _ hmaps_p hinj_p
  have hmS_le : m * S.card ≤ 4 * Holes.card := by
    nlinarith only [hS_le_2Good, hAdj_lb, hAdj_ub, hPairs_le]
  have hcube : m ^ 3 * n ≤ (4 * C * Holes.card) ^ 3 := by
    calc
      m ^ 3 * n ≤ m ^ 3 * (C * S.card) ^ 3 := Nat.mul_le_mul_left _ hmass
      _ = (C * (m * S.card)) ^ 3 := by ring
      _ ≤ (C * (4 * Holes.card)) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left C hmS_le) 3
      _ = (4 * C * Holes.card) ^ 3 := by ring
  obtain ⟨b₀, hb₀⟩ := hGood_ne
  refine ⟨hcube, nearPoints S d b₀, b₀, (mem_filter.mp hb₀).2, ?_, ?_⟩
  · intro a ha
    obtain ⟨haS, h1, h2⟩ := mem_filter.mp ha
    obtain ⟨haA, _, _, ha_ge⟩ := hmem a haS
    exact ⟨haA, ha_ge, h1, h2⟩
  · intro a ha c hc hac
    obtain ⟨haS, ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨hcS, hc1, hc2⟩ := mem_filter.mp hc
    obtain ⟨haA, _, _, ha_ge⟩ := hmem a haS
    obtain ⟨hcA, _, _, hc_ge⟩ := hmem c hcS
    have hs_le := hsep a haS c hcS hac
    refine ⟨by omega, by omega, ?_⟩
    exact disjoint_diff_not_inD4 hA Set.inter_subset_left haA hcA hac
      (fun h ↦ by have := h.2.2; omega)
      (fun h ↦ by have := h.2.2; omega)

/-- **Conditional resolution of Erdős #41 via `D₄` hole sparsity.**
If a `B₃` set satisfies the stated upper bound on missing values of
`D₄(A ∩ [1, n - 1])` in `[s, d)` (for some choice of `s ≪ n^(1/2)` and `d ≫ n^(2/3)`
at each large `n`), then `liminf A(N) / N^(1/3) = 0`. -/
theorem liminf_zero_of_few_d4_holes {A : Set ℕ} (hA : NtupleCondition A 3)
    (hfew : ∀ k C : ℕ, 1 ≤ k → 1 ≤ C →
      ∃ m r N₀ : ℕ, 1 ≤ m ∧ 2 ≤ r ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ s d : ℕ, (6 * k) ^ 3 * s ^ 2 ≤ n ∧ n ^ 2 ≤ (r * d) ^ 3 ∧
          (4 * C * ((Ico s d).filter fun h ↦ ¬ InD4 (A ∩ Set.Icc 1 (n - 1)) h).card) ^ 3 <
            m ^ 3 * n) :
    Filter.atTop.liminf (fun N : ℕ ↦ (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) = 0 := by
  apply (zero_criterion hA).mpr
  intro k hk
  by_contra! hg
  obtain ⟨C, hC, hclust⟩ := cluster_forces_many_d4_holes hA hk hg
  obtain ⟨m, r, N₀, hm, hr, hbound⟩ := hfew k C hk hC
  obtain ⟨L, hL, hscale⟩ := hclust m r hm hr
  obtain ⟨n, hn, _, hres⟩ := hscale (max L N₀) (le_max_left ..)
  obtain ⟨s, d, hs, hd, hlt⟩ := hbound n ((le_max_right ..).trans hn)
  exact (hres s d hs hd).1.not_gt hlt

#print axioms disjoint_diff_not_inD4
#print axioms d4_positive_density_at_scale
#print axioms cluster_forces_many_d4_holes
#print axioms liminf_zero_of_few_d4_holes
end Erdos41
