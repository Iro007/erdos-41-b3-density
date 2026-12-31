module

public import Erdos41.Windows

/-! Intra-cluster injection and the cluster-cubic covering bound for `B₃` sets.
For pairwise disjoint subsets `B_j ⊆ A ∩ [x_j, x_j + h)` and any fixed `l`,
the map `(y, (a, c)) ↦ y + a + h - (x_l + c)` injects `B_l × ⋃_{j ≠ l} B_j^offDiag`
into `[0, 3h)` by triple uniqueness, forcing `S₁³ ≤ 648 h K²` whenever `S₁ ≥ 4K`. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- Translation invariance gives the cubic upper bound in any interval of length `h`. -/
theorem card_cube_of_Ico {A : Set ℕ} (hA : NtupleCondition A 3) {S : Finset ℕ} {x h : ℕ}
    (hS : ∀ a ∈ S, a ∈ A ∧ x ≤ a ∧ a < x + h) :
    S.card ^ 3 ≤ 81 * h := by
  classical
  let f : ℕ → ℕ := fun a ↦ a - x + 1
  have hinj : Set.InjOn f S := by
    intro a ha b hb he
    have ha1 := (hS a ha).2.1
    have hb1 := (hS b hb).2.1
    dsimp [f] at he
    omega
  let T : Finset ℕ := S.image f
  have hT_b3 : NtupleCondition (T : Set ℕ) 3 := by
    intro I J hI hJ ci cj he
    obtain ⟨u, v, w, huv, hvw, rfl⟩ := ordered_triple ci
    obtain ⟨u', v', w', huv', hvw', rfl⟩ := ordered_triple cj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      forall_eq_or_imp, forall_eq, mem_coe, T, mem_image] at hI hJ
    obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩ := hI
    obtain ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, ⟨c', hc', rfl⟩⟩ := hJ
    have ha1 := (hS a ha).2.1
    have hb1 := (hS b hb).2.1
    have hc1 := (hS c hc).2.1
    have ha'1 := (hS a' ha').2.1
    have hb'1 := (hS b' hb').2.1
    have hc'1 := (hS c' hc').2.1
    have hsum : a + b + c = a' + b' + c' := by
      have he' : f a + f b + f c = f a' + f b' + f c' := by simpa [add_assoc] using he
      dsimp [f] at he'
      omega
    have hm : ({a, b, c} : Multiset ℕ) = {a', b', c'} := by
      apply hA
      · simpa using And.intro (hS a ha).1 (And.intro (hS b hb).1 (hS c hc).1)
      · simpa using And.intro (hS a' ha').1 (And.intro (hS b' hb').1 (hS c' hc').1)
      · simp
      · simp
      · simpa [add_assoc] using hsum
    have := congrArg (Multiset.map f) hm
    simpa [Multiset.map_cons, Multiset.map_singleton] using this
  have hT_sub : (T : Set ℕ) ⊆ Set.Icc 1 h := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    obtain ⟨_, h1, h2⟩ := hS a ha
    dsimp [f]
    exact ⟨by omega, by omega⟩
  have hcard : S.card = tally (T : Set ℕ) h := by
    rw [tally, Set.inter_eq_left.mpr hT_sub, Set.ncard_coe_finset,
      card_image_of_injOn hinj]
  rw [hcard]
  exact count_cube hT_b3 h

/-- **Intra-cluster injection budget.**
For pairwise disjoint subsets `B_j ⊆ A ∩ [x_j, x_j + h)` and any `l ∈ I`,
every triple `(y, a, c)` with `y ∈ B_l` and distinct `a, c ∈ B_j` (`j ≠ l`) maps
injectively via `y + a + h - (x_l + c)` into `[0, 3h)`. -/
theorem intra_cluster_budget {A : Set ℕ} (hA : NtupleCondition A 3) {h : ℕ}
    {I : Finset ℕ} {B : ℕ → Finset ℕ} {x : ℕ → ℕ}
    (hdisj : (I : Set ℕ).PairwiseDisjoint B)
    (hB : ∀ j ∈ I, ∀ a ∈ B j, a ∈ A ∧ x j ≤ a ∧ a < x j + h)
    {l : ℕ} (hl : l ∈ I) :
    (B l).card * ∑ j ∈ I.erase l, (B j).card * ((B j).card - 1) ≤ 3 * h := by
  classical
  let D : Finset (ℕ × ℕ) := (I.erase l).biUnion fun j ↦ (B j).offDiag
  have hD_disj : ((I.erase l : Finset ℕ) : Set ℕ).PairwiseDisjoint fun j ↦ (B j).offDiag := by
    intro i hi j hj hne
    rw [Function.onFun, disjoint_left]
    intro p hpi hpj
    have h1 := (mem_offDiag.mp hpi).1
    have h2 := (mem_offDiag.mp hpj).1
    exact disjoint_left.mp (hdisj (mem_of_mem_erase hi) (mem_of_mem_erase hj) hne) h1 h2
  have hmul_sub (m : ℕ) : m * m - m = m * (m - 1) := by
    cases m with
    | zero => simp
    | succ n =>
      have : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
      change (n + 1) * (n + 1) - (n + 1) = (n + 1) * n
      omega
  have hD_card : D.card = ∑ j ∈ I.erase l, (B j).card * ((B j).card - 1) := by
    dsimp [D]
    rw [card_biUnion hD_disj]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [offDiag_card, hmul_sub]
  let g : ℕ × (ℕ × ℕ) → ℕ := fun q ↦ q.1 + q.2.1 + h - (x l + q.2.2)
  have hmaps : Set.MapsTo g (↑(B l ×ˢ D) : Set (ℕ × ℕ × ℕ)) (↑(range (3 * h)) : Set ℕ) := by
    rintro ⟨y, a, c⟩ hq
    obtain ⟨hy, hD⟩ := mem_product.mp (mem_coe.mp hq)
    obtain ⟨j, hj, hac⟩ := mem_biUnion.mp hD
    obtain ⟨ha, hc, _⟩ := mem_offDiag.mp hac
    obtain ⟨_, hy1, hy2⟩ := hB l hl y hy
    obtain ⟨_, ha1, ha2⟩ := hB j (mem_of_mem_erase hj) a ha
    obtain ⟨_, hc1, hc2⟩ := hB j (mem_of_mem_erase hj) c hc
    rw [mem_coe, mem_range]
    dsimp [g]
    omega
  have hinj : Set.InjOn g (↑(B l ×ˢ D) : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨y, a, c⟩ hq ⟨y', a', c'⟩ hq' he
    obtain ⟨hy, hD⟩ := mem_product.mp (mem_coe.mp hq)
    obtain ⟨hy', hD'⟩ := mem_product.mp (mem_coe.mp hq')
    obtain ⟨j, hj, hac⟩ := mem_biUnion.mp hD
    obtain ⟨j', hj', hac'⟩ := mem_biUnion.mp hD'
    obtain ⟨ha, hc, hne_ac⟩ := mem_offDiag.mp hac
    obtain ⟨ha', hc', _⟩ := mem_offDiag.mp hac'
    have hjl := mem_of_mem_erase hj
    have hj'l := mem_of_mem_erase hj'
    obtain ⟨hyA, hy1, hy2⟩ := hB l hl y hy
    obtain ⟨hy'A, hy'1, hy'2⟩ := hB l hl y' hy'
    obtain ⟨haA, ha1, ha2⟩ := hB j hjl a ha
    obtain ⟨hcA, hc1, hc2⟩ := hB j hjl c hc
    obtain ⟨ha'A, ha'1, ha'2⟩ := hB j' hj'l a' ha'
    obtain ⟨hc'A, hc'1, hc'2⟩ := hB j' hj'l c' hc'
    dsimp [g] at he
    have hsum : y + a + c' = y' + a' + c := by omega
    have hm : ({y, a, c'} : Multiset ℕ) = {y', a', c} := by
      apply hA
      · simpa using And.intro hyA (And.intro haA hc'A)
      · simpa using And.intro hy'A (And.intro ha'A hcA)
      · simp
      · simp
      · simpa [add_assoc] using hsum
    have hy_mem : y ∈ ({y', a', c} : Multiset ℕ) :=
      hm ▸ (by simp : y ∈ ({y, a, c'} : Multiset ℕ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy_mem
    have hy_ne_a' : y ≠ a' := fun hye ↦
      disjoint_left.mp (hdisj hl hj'l (ne_of_mem_erase hj').symm) hy (hye ▸ ha')
    have hy_ne_c : y ≠ c := fun hye ↦
      disjoint_left.mp (hdisj hl hjl (ne_of_mem_erase hj).symm) hy (hye ▸ hc)
    have hyy' : y = y' := by
      rcases hy_mem with h1 | h2 | h3
      · exact h1
      · exact absurd h2 hy_ne_a'
      · exact absurd h3 hy_ne_c
    subst y'
    have hpair : ({a, c'} : Multiset ℕ) = {a', c} := (Multiset.cons_inj_right y).mp hm
    have ha_mem : a ∈ ({a', c} : Multiset ℕ) :=
      hpair ▸ (by simp : a ∈ ({a, c'} : Multiset ℕ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
    have haa' : a = a' := ha_mem.resolve_right hne_ac
    have hcc' : c = c' := by omega
    subst a' c'
    rfl
  calc
    (B l).card * ∑ j ∈ I.erase l, (B j).card * ((B j).card - 1)
        = (B l ×ˢ D).card := by rw [card_product, hD_card]
    _ ≤ (range (3 * h)).card := card_le_card_of_injOn g hmaps hinj
    _ = 3 * h := card_range (3 * h)

/-- **Cluster-cubic bound.** If pairwise disjoint subsets `B_j ⊆ A ∩ [x_j, x_j + h)`
indexed by `I` have total cardinality `S₁ ≥ 4 |I|`, then `S₁³ ≤ 648 h |I|²`. -/
theorem cluster_cubic_bound {A : Set ℕ} (hA : NtupleCondition A 3) {h : ℕ}
    {I : Finset ℕ} {B : ℕ → Finset ℕ} {x : ℕ → ℕ}
    (hdisj : (I : Set ℕ).PairwiseDisjoint B)
    (hB : ∀ j ∈ I, ∀ a ∈ B j, a ∈ A ∧ x j ≤ a ∧ a < x j + h)
    (hbig : 4 * I.card ≤ ∑ j ∈ I, (B j).card) :
    (∑ j ∈ I, (B j).card) ^ 3 ≤ 648 * h * I.card ^ 2 := by
  by_cases hI : I.Nonempty
  · obtain ⟨l, hl, hmax⟩ := exists_max_image I (fun j ↦ (B j).card) hI
    let M := (B l).card
    let S₁ := ∑ j ∈ I, (B j).card
    let K := I.card
    have hK_pos : 1 ≤ K := card_pos.mpr hI
    have hS₁_le : S₁ ≤ K * M := by
      calc
        S₁ ≤ ∑ _ ∈ I, M := sum_le_sum hmax
        _ = K * M := by simp [K]
    by_cases hdom : S₁ ≤ 2 * M
    · have hM_cube : M ^ 3 ≤ 81 * h := card_cube_of_Ico hA (hB l hl)
      have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK_pos
      calc
        S₁ ^ 3 ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left hdom 3
        _ = 8 * M ^ 3 := by ring
        _ ≤ 8 * (81 * h) := Nat.mul_le_mul_left 8 hM_cube
        _ = 648 * h * 1 := by ring
        _ ≤ 648 * h * K ^ 2 := Nat.mul_le_mul_left (648 * h) hK2
    · let R := ∑ j ∈ I.erase l, (B j).card
      let D := ∑ j ∈ I.erase l, (B j).card * ((B j).card - 1)
      have hsum : R + M = S₁ := sum_erase_add I (fun j ↦ (B j).card) hl
      have hS₁_le_2R : S₁ ≤ 2 * R := by omega
      have h2K_le_R : 2 * K ≤ R := by omega
      have hsq_eq : ∑ j ∈ I.erase l, (B j).card ^ 2 = R + D := by
        dsimp [R, D]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        cases (B j).card with
        | zero => simp
        | succ n => simp; ring
      have hcs : R ^ 2 ≤ K * (R + D) := by
        have h1 : (∑ j ∈ I.erase l, (B j).card) ^ 2 ≤
            (I.erase l).card * ∑ j ∈ I.erase l, (B j).card ^ 2 := by
          have := sum_mul_sq_le_sq_mul_sq (I.erase l) (fun _ ↦ 1) (fun j ↦ (B j).card)
          simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using this
        have hcard_le : (I.erase l).card ≤ K := (card_erase_le (s := I) (a := l))
        rw [hsq_eq] at h1
        exact h1.trans (Nat.mul_le_mul_right (R + D) hcard_le)
      have hR2_le : R ^ 2 ≤ 2 * K * D := by
        have hKR : 2 * K * R ≤ R ^ 2 := by
          calc
            2 * K * R ≤ R * R := Nat.mul_le_mul_right R h2K_le_R
            _ = R ^ 2 := by ring
        linarith only [hcs, hKR]
      have hbudget : M * D ≤ 3 * h := intra_cluster_budget hA hdisj hB hl
      have hMR2 : M * R ^ 2 ≤ 6 * K * h := by
        calc
          M * R ^ 2 ≤ M * (2 * K * D) := Nat.mul_le_mul_left M hR2_le
          _ = 2 * K * (M * D) := by ring
          _ ≤ 2 * K * (3 * h) := Nat.mul_le_mul_left (2 * K) hbudget
          _ = 6 * K * h := by ring
      calc
        S₁ ^ 3 = S₁ * S₁ ^ 2 := by ring
        _ ≤ (K * M) * (2 * R) ^ 2 :=
          Nat.mul_le_mul hS₁_le (Nat.pow_le_pow_left hS₁_le_2R 2)
        _ = 4 * K * (M * R ^ 2) := by ring
        _ ≤ 4 * K * (6 * K * h) := Nat.mul_le_mul_left (4 * K) hMR2
        _ = 24 * h * K ^ 2 := by ring
        _ ≤ 648 * h * K ^ 2 := Nat.mul_le_mul_right (K ^ 2) (by omega)
  · simp [not_nonempty_iff_eq_empty.mp hI]

/-- **Covering cubic bound.** Any finite `B₃` subset `S` covered by `K` possibly
overlapping half-open intervals `[x_j, x_j + h)` with `|S| ≥ 4K` satisfies
`|S|³ ≤ 648 h K²`. -/
theorem covering_cubic_bound {A : Set ℕ} (hA : NtupleCondition A 3) {h : ℕ}
    {S I : Finset ℕ} {x : ℕ → ℕ}
    (hcover : ∀ a ∈ S, a ∈ A ∧ ∃ j ∈ I, x j ≤ a ∧ a < x j + h)
    (hbig : 4 * I.card ≤ S.card) :
    S.card ^ 3 ≤ 648 * h * I.card ^ 2 := by
  classical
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
  rw [← hsum]
  exact cluster_cubic_bound hA hdisj hB (hsum.symm ▸ hbig)

/-- **Global intra-cluster density bound.** Pairing any family of pairwise disjoint
clusters `B_j ⊆ A ∩ [x_j, x_j + H)` lying above `H` with the initial segment
`A ∩ [1, H]` gives `A(H) * ∑_j |B_j|(|B_j| - 1) ≤ 3H`. -/
theorem global_intra_cluster_density_bound {A : Set ℕ} (hA : NtupleCondition A 3) {H : ℕ}
    {I : Finset ℕ} {B : ℕ → Finset ℕ} {x : ℕ → ℕ}
    (hdisj : (I : Set ℕ).PairwiseDisjoint B)
    (hB : ∀ j ∈ I, ∀ a ∈ B j, a ∈ A ∧ x j ≤ a ∧ a < x j + H)
    (hgt : ∀ j ∈ I, ∀ a ∈ B j, H < a) :
    tally A H * ∑ j ∈ I, (B j).card * ((B j).card - 1) ≤ 3 * H := by
  classical
  let l₀ := I.sup id + 1
  have hl₀ : l₀ ∉ I := by
    intro hmem
    have := le_sup (f := id) hmem
    dsimp [l₀, id] at this
    omega
  let I' := insert l₀ I
  let B₀ := (Icc 1 H).filter (· ∈ A)
  let B' (j : ℕ) := if j = l₀ then B₀ else B j
  let x' (j : ℕ) := if j = l₀ then 1 else x j
  have hdisj' : (I' : Set ℕ).PairwiseDisjoint B' := by
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl | hiI <;> rcases mem_insert.mp hj with rfl | hjI
    · exact absurd rfl hne
    · have hne_j : j ≠ l₀ := fun he ↦ hl₀ (he ▸ hjI)
      rw [Function.onFun, disjoint_left]
      intro a ha1 ha2
      simp only [B', ite_eq_left rfl, B₀, mem_filter, mem_Icc] at ha1
      simp only [B', ite_eq_right hne_j] at ha2
      have := hgt j hjI a ha2
      omega
    · have hne_i : i ≠ l₀ := fun he ↦ hl₀ (he ▸ hiI)
      rw [Function.onFun, disjoint_left]
      intro a ha1 ha2
      simp only [B', ite_eq_right hne_i] at ha1
      simp only [B', ite_eq_left rfl, B₀, mem_filter, mem_Icc] at ha2
      have := hgt i hiI a ha1
      omega
    · have hne_i : i ≠ l₀ := fun he ↦ hl₀ (he ▸ hiI)
      have hne_j : j ≠ l₀ := fun he ↦ hl₀ (he ▸ hjI)
      simpa only [Function.onFun, B', ite_eq_right hne_i, ite_eq_right hne_j] using
        hdisj hiI hjI hne
  have hB' : ∀ j ∈ I', ∀ a ∈ B' j, a ∈ A ∧ x' j ≤ a ∧ a < x' j + H := by
    intro j hj a ha
    rcases mem_insert.mp hj with rfl | hjI
    · simp only [B', ite_eq_left rfl, B₀, mem_filter, mem_Icc] at ha
      simp only [x', ite_eq_left rfl]
      exact ⟨ha.2, ha.1.1, by omega⟩
    · have hne : j ≠ l₀ := fun he ↦ hl₀ (he ▸ hjI)
      simp only [B', ite_eq_right hne] at ha
      simp only [x', ite_eq_right hne]
      exact hB j hjI a ha
  have hmain := intra_cluster_budget hA hdisj' hB' (mem_insert_self l₀ I)
  have hcard0 : (B' l₀).card = tally A H := by
    simp only [B', ite_eq_left rfl, B₀]
    exact (tally_eq_card A H).symm
  have herase : I'.erase l₀ = I := erase_insert hl₀
  rw [hcard0, herase] at hmain
  have heq : ∑ j ∈ I, (B' j).card * ((B' j).card - 1) =
      ∑ j ∈ I, (B j).card * ((B j).card - 1) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ l₀ := fun he ↦ hl₀ (he ▸ hj)
    simp [B', hne]
  rwa [heq] at hmain

#print axioms card_cube_of_Ico
#print axioms intra_cluster_budget
#print axioms cluster_cubic_bound
#print axioms covering_cubic_bound
#print axioms global_intra_cluster_density_bound
end Erdos41
