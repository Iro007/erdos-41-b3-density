module

public import Erdos41.Finite

/-! Pair windows. Let `A` be a B₃ set. The windows `[a + b, a + b + h)`
attached to the pairs `0 < a ≤ b` of `A` contain at most `h` elements in
total, because `c - a - b` determines the triple `(a, b, c)`. Weighting the
pairs by `1 / A(b)` turns windows that stay populated over many scales into a
contradiction. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- The number of elements of `A` in `[x, x + h)`. -/
def window (A : Set ℕ) (x h : ℕ) : ℕ := (A ∩ Set.Ico x (x + h)).ncard

theorem window_eq (A : Set ℕ) [DecidablePred (· ∈ A)] (x h : ℕ) :
    window A x h = ((Ico x (x + h)).filter (· ∈ A)).card := by
  rw [window, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

theorem tally_eq_card (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    tally A N = ((Icc 1 N).filter (· ∈ A)).card := by
  rw [tally, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Icc, coe_filter, mem_Icc, Set.mem_ofPred_eq]
  tauto

/-- **Pair-window budget.** Distinct triples `a ≤ b < c` with `c - a - b < h`
have distinct values of `c - a - b`. -/
theorem pair_window {A : Set ℕ} (hA : NtupleCondition A 3) (h : ℕ) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ 0 < p.1 ∧ p.1 ≤ p.2) :
    ∑ p ∈ P, window A (p.1 + p.2) h ≤ h := by
  classical
  let S : ℕ × ℕ → Finset ℕ := fun p ↦ (Ico (p.1 + p.2) (p.1 + p.2 + h)).filter (· ∈ A)
  have hsum : ∑ p ∈ P, window A (p.1 + p.2) h = (P.sigma S).card := by
    rw [card_sigma]
    exact sum_congr rfl fun p _ ↦ window_eq A _ _
  rw [hsum]
  let f : (Σ _ : ℕ × ℕ, ℕ) → ℕ := fun q ↦ q.2 - (q.1.1 + q.1.2)
  have hmaps : Set.MapsTo f (P.sigma S) (range h) := by
    rintro ⟨p, c⟩ hq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, S, mem_filter, mem_Ico] at hq
    simp only [coe_range, Set.mem_Iio, f]
    omega
  have hinj : Set.InjOn f (P.sigma S) := by
    rintro ⟨⟨a, b⟩, c⟩ hq ⟨⟨a', b'⟩, c'⟩ hq' hf
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, S, mem_filter, mem_Ico] at hq hq'
    obtain ⟨hp, ⟨hc1, hc2⟩, hc⟩ := hq
    obtain ⟨hp', ⟨hc1', hc2'⟩, hc'⟩ := hq'
    obtain ⟨ha, hb, ha0, hab⟩ := hP _ hp
    obtain ⟨ha', hb', ha0', hab'⟩ := hP _ hp'
    simp only [f] at hf hc1 hc2 hc1' hc2' ha0 hab ha0' hab'
    have he : a + b + c' = a' + b' + c := by omega
    have hm : ({a, b, c'} : Multiset ℕ) = {a', b', c} := by
      apply hA
      · simpa using And.intro ha (And.intro hb hc')
      · simpa using And.intro ha' (And.intro hb' hc)
      · simp
      · simp
      · simpa [add_assoc] using he
    have h1 : a ∈ ({a', b', c} : Multiset ℕ) := hm ▸ (by simp : a ∈ ({a, b, c'} : Multiset ℕ))
    have h2 : a' ∈ ({a, b, c'} : Multiset ℕ) :=
      hm.symm ▸ (by simp : a' ∈ ({a', b', c} : Multiset ℕ))
    have h3 : c ∈ ({a, b, c'} : Multiset ℕ) :=
      hm.symm ▸ (by simp : c ∈ ({a', b', c} : Multiset ℕ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2 h3
    have hcc : c = c' := by omega
    have haa : a = a' := by omega
    have hbb : b = b' := by omega
    subst hcc haa hbb
    rfl
  calc (P.sigma S).card ≤ (range h).card := card_le_card_of_injOn f hmaps hinj
    _ = h := card_range h

private theorem five_eighths {K Z : ℝ} (hK : 0 ≤ K) (hZ : 0 ≤ Z) (h : K ^ 3 ≤ 4 * Z ^ 3) :
    5 / 8 * K ≤ Z := by
  by_contra hlt
  have h1 : Z ^ 3 < (5 / 8 * K) ^ 3 := pow_lt_pow_left₀ (not_le.mp hlt) hZ (by norm_num)
  have h2 : (5 / 8 * K) ^ 3 = 125 / 512 * K ^ 3 := by ring
  nlinarith [pow_nonneg hK 3, pow_nonneg hZ 3]

/-- **Harmonic budget.** If `A(b) ≥ c b^{1/3}` for `b ∈ B` and every window of
length `h` after a pair sum `a + b` (`0 < a ≤ b`, `b ∈ B`) holds at least
`η h (a+b)^{-2/3}` elements, then `η c² ∑_{b ∈ B} 1/A(b) ≤ 8/5`. Both
hypotheses are written in cubed form. -/
theorem harmonic_budget {A : Set ℕ} (hA : NtupleCondition A 3) {h : ℕ} (hh : 0 < h)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (B : Finset ℕ) (hB : ∀ b ∈ B, b ∈ A ∧ 0 < b)
    (hgrow : ∀ b ∈ B, c ^ 3 * b ≤ (tally A b : ℝ) ^ 3)
    (hwin : ∀ b ∈ B, ∀ a ∈ A, 0 < a → a ≤ b →
      η ^ 3 * (h : ℝ) ^ 3 ≤ (window A (a + b) h : ℝ) ^ 3 * ((a : ℝ) + b) ^ 2) :
    η * c ^ 2 * ∑ b ∈ B, (1 : ℝ) / tally A b ≤ 8 / 5 := by
  classical
  let T : ℕ → Finset ℕ := fun b ↦ (Icc 1 b).filter (· ∈ A)
  let P : Finset (ℕ × ℕ) := B.biUnion fun b ↦ (T b).image fun a ↦ (a, b)
  have hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ 0 < p.1 ∧ p.1 ≤ p.2 := by
    intro p hp
    simp only [P, T, mem_biUnion, mem_image, mem_filter, mem_Icc] at hp
    obtain ⟨b, hb, a, ⟨⟨ha1, hab⟩, ha⟩, rfl⟩ := hp
    exact ⟨ha, (hB b hb).1, ha1, hab⟩
  have hsplit : ∑ p ∈ P, window A (p.1 + p.2) h =
      ∑ b ∈ B, ∑ a ∈ T b, window A (a + b) h := by
    rw [sum_biUnion]
    · refine sum_congr rfl fun b _ ↦ ?_
      rw [sum_image]
      intro x _ y _ hxy
      simpa using hxy
    · intro b _ b' _ hbb'
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      simp only [mem_image] at hp hp'
      obtain ⟨x, _, rfl⟩ := hp
      obtain ⟨y, _, he⟩ := hp'
      exact hbb' (congrArg Prod.snd he).symm
  have hbudget : (∑ b ∈ B, ∑ a ∈ T b, (window A (a + b) h : ℝ)) ≤ h := by
    have := pair_window hA h P hP
    rw [hsplit] at this
    exact_mod_cast this
  have hlower : ∀ b ∈ B,
      5 / 8 * (η * h * c ^ 2) * (1 / (tally A b : ℝ)) ≤ ∑ a ∈ T b, (window A (a + b) h : ℝ) := by
    intro b hb
    obtain ⟨hbA, hb0⟩ := hB b hb
    have hcard : (T b).card = tally A b := (tally_eq_card A b).symm
    have hrpos : 0 < tally A b := by
      rw [← hcard]
      exact card_pos.mpr ⟨b, by simp only [T, mem_filter, mem_Icc]; exact ⟨⟨hb0, le_rfl⟩, hbA⟩⟩
    have hr0 : (0 : ℝ) < tally A b := by exact_mod_cast hrpos
    have hterm : ∀ a ∈ T b,
        5 / 8 * (η * h * c ^ 2) ≤ (window A (a + b) h : ℝ) * (tally A b : ℝ) ^ 2 := by
      intro a ha
      simp only [T, mem_filter, mem_Icc] at ha
      obtain ⟨⟨ha1, hab⟩, haA⟩ := ha
      have hw := hwin b hb a haA ha1 hab
      apply five_eighths (by positivity) (by positivity)
      have hab' : (a : ℝ) + b ≤ 2 * b := by
        have : a + b ≤ 2 * b := by omega
        exact_mod_cast this
      have hsq : ((a : ℝ) + b) ^ 2 ≤ 4 * (b : ℝ) ^ 2 := by
        have h0 : (0 : ℝ) ≤ (a : ℝ) + b := by positivity
        nlinarith
      have h6 : c ^ 6 * (b : ℝ) ^ 2 ≤ (tally A b : ℝ) ^ 6 := by
        have hg := hgrow b hb
        have h0 : 0 ≤ c ^ 3 * (b : ℝ) := by positivity
        have := pow_le_pow_left₀ h0 hg 2
        calc c ^ 6 * (b : ℝ) ^ 2 = (c ^ 3 * b) ^ 2 := by ring
          _ ≤ ((tally A b : ℝ) ^ 3) ^ 2 := this
          _ = (tally A b : ℝ) ^ 6 := by ring
      set w : ℝ := (window A (a + b) h : ℝ)
      set r : ℝ := (tally A b : ℝ)
      have hw0 : 0 ≤ w := by positivity
      calc (η * h * c ^ 2) ^ 3 = η ^ 3 * (h : ℝ) ^ 3 * c ^ 6 := by ring
        _ ≤ w ^ 3 * ((a : ℝ) + b) ^ 2 * c ^ 6 := by gcongr
        _ ≤ w ^ 3 * (4 * (b : ℝ) ^ 2) * c ^ 6 := by gcongr
        _ = 4 * w ^ 3 * (c ^ 6 * (b : ℝ) ^ 2) := by ring
        _ ≤ 4 * w ^ 3 * r ^ 6 := by gcongr
        _ = 4 * (w * r ^ 2) ^ 3 := by ring
    have hsum := sum_le_sum hterm
    rw [sum_const, hcard, nsmul_eq_mul, ← sum_mul] at hsum
    rw [mul_one_div, div_le_iff₀ hr0]
    nlinarith
  have htotal : 5 / 8 * (η * h * c ^ 2) * ∑ b ∈ B, (1 : ℝ) / tally A b ≤ h := by
    rw [mul_sum]
    exact (sum_le_sum hlower).trans hbudget
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have key : 5 / 8 * (η * c ^ 2 * ∑ b ∈ B, (1 : ℝ) / tally A b) * h ≤ 1 * h := by
    nlinarith
  have := le_of_mul_le_mul_right key hh0
  linarith

theorem tally_mono (A : Set ℕ) {x y : ℕ} (hxy : x ≤ y) : tally A x ≤ tally A y := by
  classical
  rw [tally_eq_card, tally_eq_card]
  apply card_le_card
  intro z hz
  simp only [mem_filter, mem_Icc] at hz ⊢
  exact ⟨⟨hz.1.1, hz.1.2.trans hxy⟩, hz.2⟩

theorem tally_pos {A : Set ℕ} {b : ℕ} (hb : b ∈ A) (hb1 : 1 ≤ b) : 0 < tally A b := by
  classical
  rw [tally_eq_card]
  exact card_pos.mpr ⟨b, by simp only [mem_filter, mem_Icc]; exact ⟨⟨hb1, le_rfl⟩, hb⟩⟩

theorem tally_split (A : Set ℕ) [DecidablePred (· ∈ A)] {x y : ℕ} (hxy : x ≤ y) :
    tally A y = tally A x + ((Ioc x y).filter (· ∈ A)).card := by
  have hdisj : Disjoint ((Icc 1 x).filter (· ∈ A)) ((Ioc x y).filter (· ∈ A)) := by
    rw [disjoint_left]
    intro z hz hz'
    simp only [mem_filter, mem_Icc, mem_Ioc] at hz hz'
    omega
  rw [tally_eq_card, tally_eq_card, ← card_union_eq_card_add_card.mpr hdisj]
  congr 1
  ext z
  simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hz⟩
    by_cases hzx : z ≤ x
    · exact Or.inl ⟨⟨h1, hzx⟩, hz⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, hz⟩
  · rintro (⟨⟨h1, h2⟩, hz⟩ | ⟨⟨h1, h2⟩, hz⟩)
    · exact ⟨⟨h1, h2.trans hxy⟩, hz⟩
    · exact ⟨⟨by omega, h2⟩, hz⟩

theorem window_le_tally (A : Set ℕ) {y h N : ℕ} (hy : 1 ≤ y) (hN : y + h ≤ N + 1) :
    window A y h ≤ tally A N := by
  classical
  rw [window_eq, tally_eq_card]
  apply card_le_card
  intro z hz
  simp only [mem_filter, mem_Ico, mem_Icc] at hz ⊢
  exact ⟨⟨by omega, by omega⟩, hz.2⟩

/-- Along a chain where `A` doubles, the elements past each step contribute at
least `1/2` to `∑ 1/A(b)`. -/
theorem chain_sum (A : Set ℕ) [DecidablePred (· ∈ A)] (X : ℕ → ℕ) (k : ℕ)
    (hpos : 0 < tally A (X 0)) (hmono : ∀ i < k, X i ≤ X (i + 1))
    (hdouble : ∀ i < k, 2 * tally A (X i) ≤ tally A (X (i + 1))) :
    X 0 ≤ X k ∧ 0 < tally A (X k) ∧
      (k : ℝ) / 2 ≤ ∑ b ∈ (Ioc (X 0) (X k)).filter (· ∈ A), (1 : ℝ) / tally A b := by
  induction k with
  | zero => simp [hpos]
  | succ k ih =>
    obtain ⟨h0k, hposk, hsum⟩ :=
      ih (fun i hi ↦ hmono i (by omega)) (fun i hi ↦ hdouble i (by omega))
    have hk1 : X k ≤ X (k + 1) := hmono k (by omega)
    have hd : 2 * tally A (X k) ≤ tally A (X (k + 1)) := hdouble k (by omega)
    have hpos1 : 0 < tally A (X (k + 1)) := by omega
    refine ⟨h0k.trans hk1, hpos1, ?_⟩
    have hunion : (Ioc (X 0) (X (k + 1))).filter (· ∈ A) =
        (Ioc (X 0) (X k)).filter (· ∈ A) ∪ (Ioc (X k) (X (k + 1))).filter (· ∈ A) := by
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc h0k hk1]
    have hdisj : Disjoint ((Ioc (X 0) (X k)).filter (· ∈ A))
        ((Ioc (X k) (X (k + 1))).filter (· ∈ A)) := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [mem_filter, mem_Ioc] at hz hz'
      omega
    rw [hunion, sum_union hdisj]
    have hT : (0 : ℝ) < tally A (X (k + 1)) := by exact_mod_cast hpos1
    have hcard := tally_split A hk1
    have hc2 : tally A (X (k + 1)) ≤ 2 * ((Ioc (X k) (X (k + 1))).filter (· ∈ A)).card := by
      omega
    have hc2' : (tally A (X (k + 1)) : ℝ) ≤
        2 * (((Ioc (X k) (X (k + 1))).filter (· ∈ A)).card : ℝ) := by exact_mod_cast hc2
    have hle : ∀ b ∈ (Ioc (X k) (X (k + 1))).filter (· ∈ A),
        (1 : ℝ) / tally A (X (k + 1)) ≤ 1 / tally A b := by
      intro b hb
      simp only [mem_filter, mem_Ioc] at hb
      have hb0 : 0 < tally A b := tally_pos hb.2 (by omega)
      have hb1 : tally A b ≤ tally A (X (k + 1)) := tally_mono A hb.1.2
      exact one_div_le_one_div_of_le (by exact_mod_cast hb0) (by exact_mod_cast hb1)
    have hblock : (1 : ℝ) / 2 ≤
        ∑ b ∈ (Ioc (X k) (X (k + 1))).filter (· ∈ A), (1 : ℝ) / tally A b := by
      refine le_trans ?_ (sum_le_sum hle)
      rw [sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ hT]
      linarith
    push_cast
    linarith

/-- **Doubling budget.** Suppose `A(x) ≥ c x^{1/3}` on `(X 0, X k]`, the count
`A` doubles along the chain `X 0 ≤ ⋯ ≤ X k`, and every window `[x, x + h)` with
`X 0 < x ≤ 2 X k` holds at least `η h x^{-2/3}` elements. Then
`η c² k ≤ 16/5`. -/
theorem doubling_budget {A : Set ℕ} (hA : NtupleCondition A 3) {h : ℕ} (hh : 0 < h)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (X : ℕ → ℕ) (k : ℕ)
    (hpos : 0 < tally A (X 0)) (hmono : ∀ i < k, X i ≤ X (i + 1))
    (hdouble : ∀ i < k, 2 * tally A (X i) ≤ tally A (X (i + 1)))
    (hgrow : ∀ x, X 0 < x → x ≤ X k → c ^ 3 * x ≤ (tally A x : ℝ) ^ 3)
    (hwin : ∀ x, X 0 < x → x ≤ 2 * X k →
      η ^ 3 * (h : ℝ) ^ 3 ≤ (window A x h : ℝ) ^ 3 * (x : ℝ) ^ 2) :
    η * c ^ 2 * k ≤ 16 / 5 := by
  classical
  obtain ⟨-, -, hchain⟩ := chain_sum A X k hpos hmono hdouble
  have hbud := harmonic_budget hA hh hc hη ((Ioc (X 0) (X k)).filter (· ∈ A))
    (fun b hb ↦ by
      simp only [mem_filter, mem_Ioc] at hb
      exact ⟨hb.2, by omega⟩)
    (fun b hb ↦ by
      simp only [mem_filter, mem_Ioc] at hb
      exact hgrow b hb.1.1 hb.1.2)
    (fun b hb a _ ha0 hab ↦ by
      simp only [mem_filter, mem_Ioc] at hb
      have := hwin (a + b) (by omega) (by omega)
      push_cast at this
      exact this)
  have hηc : 0 ≤ η * c ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hchain hηc]

private theorem growth_of_windows {A : Set ℕ} {η : ℝ} (hη : 0 < η) {x₁ : ℕ}
    (hx : ∀ x, x₁ ≤ x → η ^ 3 * (x : ℝ) ^ 3 ≤ (window A x x : ℝ) ^ 3 * (x : ℝ) ^ 2)
    {N : ℕ} (hN : 2 * (x₁ + 1) ≤ N) : (η / 2) ^ 3 * N ≤ (tally A N : ℝ) ^ 3 := by
  set y := N / 2 with hy
  have hy1 : x₁ + 1 ≤ y := by omega
  have hyN : y + y ≤ N + 1 := by omega
  have hwt : window A y y ≤ tally A N := window_le_tally A (by omega) hyN
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have h1 : η ^ 3 * (y : ℝ) ≤ (window A y y : ℝ) ^ 3 := by
    have := hx y (by omega)
    have hy2 : (0 : ℝ) < (y : ℝ) ^ 2 := by positivity
    nlinarith
  have h2 : (window A y y : ℝ) ^ 3 ≤ (tally A N : ℝ) ^ 3 := by
    have : (window A y y : ℝ) ≤ tally A N := by exact_mod_cast hwt
    exact pow_le_pow_left₀ (by positivity) this 3
  have h3 : (N : ℝ) ≤ 3 * y := by
    have : N ≤ 3 * y := by omega
    exact_mod_cast this
  have h4 : (η / 2) ^ 3 * N ≤ η ^ 3 * y := by
    have : (η / 2) ^ 3 = η ^ 3 / 8 := by ring
    rw [this]
    have hη3 : 0 < η ^ 3 := by positivity
    nlinarith
  linarith

/-- **No uniformly regular B₃ profile.** No B₃ set has, for one fixed `η > 0` and
every relative resolution `κ > 0`, all windows `[x, x + h)` with
`κ x ≤ h ≤ x` (and `x` large) holding at least `η h x^{-2/3}` elements. -/
theorem no_uniform_regularity {A : Set ℕ} (hA : NtupleCondition A 3) {η : ℝ} (hη : 0 < η)
    (hreg : ∀ κ : ℝ, 0 < κ → ∃ x₀ : ℕ, ∀ x h : ℕ, x₀ ≤ x → κ * x ≤ h → h ≤ x →
      η ^ 3 * (h : ℝ) ^ 3 ≤ (window A x h : ℝ) ^ 3 * (x : ℝ) ^ 2) : False := by
  set c : ℝ := η / 2 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨x₁, hx₁⟩ := hreg 1 one_pos
  have hgrowth : ∀ N : ℕ, 2 * (x₁ + 1) ≤ N → c ^ 3 * N ≤ (tally A N : ℝ) ^ 3 :=
    fun N hN ↦ growth_of_windows hη
      (fun x hx ↦ hx₁ x x hx (by rw [one_mul]) le_rfl) hN
  set k : ℕ := ⌊16 / (5 * η * c ^ 2)⌋₊ + 1 with hk_def
  have hk : 16 / 5 < η * c ^ 2 * k := by
    have h1 : 16 / (5 * η * c ^ 2) < (k : ℝ) := by
      rw [hk_def]
      push_cast
      exact Nat.lt_floor_add_one _
    have hpos : 0 < η * c ^ 2 := by positivity
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  set M : ℕ := ⌈648 / c ^ 3⌉₊ + 1 with hM_def
  have hM1 : 1 ≤ M := by omega
  have hM : 648 ≤ c ^ 3 * M := by
    have h1 : 648 / c ^ 3 ≤ (M : ℝ) := by
      rw [hM_def]
      push_cast
      linarith [Nat.le_ceil (648 / c ^ 3)]
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  obtain ⟨x₀, hx₀⟩ := hreg (1 / (2 * (M : ℝ) ^ k)) (by positivity)
  set X₀ : ℕ := x₀ + 2 * (x₁ + 1) with hX₀
  let X : ℕ → ℕ := fun i ↦ X₀ * M ^ i
  have hXge : ∀ i, X₀ ≤ X i := fun i ↦ Nat.le_mul_of_pos_right _ (by positivity)
  have hpos : 0 < tally A (X 0) := by
    have hg := hgrowth X₀ (by omega)
    have h0 : (0 : ℝ) < c ^ 3 * X₀ := by
      have : (0 : ℝ) < X₀ := by exact_mod_cast (show 0 < X₀ by omega)
      positivity
    have h3 : (0 : ℝ) < (tally A X₀ : ℝ) ^ 3 := lt_of_lt_of_le h0 hg
    have h4 : 0 < tally A X₀ := by
      rcases Nat.eq_zero_or_pos (tally A X₀) with hz | hz
      · rw [hz] at h3
        norm_num at h3
      · exact hz
    simpa [X] using h4
  have hdouble : ∀ i < k, 2 * tally A (X i) ≤ tally A (X (i + 1)) := by
    intro i _
    have hcube := count_cube hA (X i)
    have hg := hgrowth (X (i + 1)) (le_trans (by omega) (hXge (i + 1)))
    have hXi : (X (i + 1) : ℝ) = M * X i := by
      simp only [X]
      push_cast
      ring
    have h8 : ((2 * tally A (X i) : ℕ) : ℝ) ^ 3 ≤ (tally A (X (i + 1)) : ℝ) ^ 3 := by
      have hc81 : ((tally A (X i) : ℕ) : ℝ) ^ 3 ≤ 81 * (X i : ℝ) := by exact_mod_cast hcube
      have hXi0 : (0 : ℝ) ≤ X i := by positivity
      calc ((2 * tally A (X i) : ℕ) : ℝ) ^ 3 = 8 * ((tally A (X i) : ℕ) : ℝ) ^ 3 := by
            push_cast; ring
        _ ≤ 8 * (81 * (X i : ℝ)) := by gcongr
        _ = 648 * X i := by ring
        _ ≤ c ^ 3 * M * X i := by gcongr
        _ = c ^ 3 * X (i + 1) := by rw [hXi]; ring
        _ ≤ (tally A (X (i + 1)) : ℝ) ^ 3 := hg
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : (3 : ℕ) ≠ 0)).mp h8
    exact_mod_cast this
  have hbound := doubling_budget hA (h := X₀) (by omega) hc hη X k hpos
    (fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))) hdouble
    (fun x hx _ ↦ hgrowth x (by
      have : X₀ < x := by simpa [X] using hx
      omega))
    (fun x hx hx2 ↦ by
      have hx' : X₀ < x := by simpa [X] using hx
      apply hx₀ x X₀ (by omega)
      · have hMk : (0 : ℝ) < (M : ℝ) ^ k := by positivity
        have hx2' : (x : ℝ) ≤ 2 * (X₀ * (M : ℝ) ^ k) := by
          have : x ≤ 2 * (X₀ * M ^ k) := hx2
          exact_mod_cast this
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        linarith
      · omega)
  linarith

section Regular
open Filter Topology

private theorem cube_root_lower {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    1 + t / 5 ≤ (1 + t) ^ (1 / 3 : ℝ) := by
  have h1 : (1 + t / 5) ^ 3 ≤ 1 + t := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht2),
      mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.mpr ht2)]
  have h2 : 0 ≤ 1 + t / 5 := by linarith
  calc 1 + t / 5 = ((1 + t / 5) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2]
        norm_num
    _ ≤ (1 + t) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem window_add_tally (A : Set ℕ) {x h : ℕ} (hx : 1 ≤ x) :
    window A x h + tally A (x - 1) = tally A (x - 1 + h) := by
  classical
  rw [tally_split A (show x - 1 ≤ x - 1 + h by omega), window_eq]
  have he : Ioc (x - 1) (x - 1 + h) = Ico x (x + h) := by
    ext z
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, add_comm]

/-- **Regular variation.** If the counting function of a B₃ set is regularly
varying with index `1/3`, i.e. `A(⌊λN⌋)/A(N) → λ^{1/3}` for `1 ≤ λ ≤ 3`, then
the lower limit in Erdős #41 vanishes. Helm's theorem is the case
`A(N) ~ c N^{1/3}`. -/
theorem regularly_varying {A : Set ℕ} (hA : NtupleCondition A 3)
    (hrv : ∀ l : ℝ, 1 ≤ l → l ≤ 3 →
      Tendsto (fun N : ℕ ↦ (tally A ⌊l * N⌋₊ : ℝ) / tally A N) atTop
        (𝓝 (l ^ (1 / 3 : ℝ)))) :
    atTop.liminf (fun N : ℕ ↦ (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) = 0 := by
  change atTop.liminf (ratio A) = 0
  rw [zero_criterion hA]
  intro k hk
  by_contra hcon
  have hk' : ∀ N : ℕ, N ≤ (k * (tally A N + 1)) ^ 3 :=
    fun N ↦ not_lt.mp fun h ↦ hcon ⟨N, h⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgrow : ∀ N : ℕ, (2 * k) ^ 3 ≤ N →
      1 ≤ tally A N ∧ (N : ℝ) ≤ (2 * k * tally A N : ℝ) ^ 3 := by
    intro N hN
    have h1 := hk' N
    have ht : 1 ≤ tally A N := by
      by_contra h0
      have h00 : tally A N = 0 := by omega
      rw [h00] at h1
      have hlt : k ^ 3 < (2 * k) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      simp only [zero_add, mul_one] at h1
      omega
    refine ⟨ht, ?_⟩
    have h2 : k * (tally A N + 1) ≤ 2 * k * tally A N := by nlinarith
    have h3 : N ≤ (2 * k * tally A N) ^ 3 := h1.trans (Nat.pow_le_pow_left h2 3)
    exact_mod_cast h3
  apply no_uniform_regularity hA (η := 19 / (320 * k)) (by positivity)
  intro κ hκ
  set δ : ℝ := min κ 1 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδκ : 4 * δ ≤ κ := by
    have := min_le_left κ 1
    rw [hδ]
    linarith
  set m : ℕ := ⌊2 / δ⌋₊ with hm
  have hev : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.range (m + 1),
      (1 + j * δ) ^ (1 / 3 : ℝ) - δ / 8 < (tally A ⌊(1 + j * δ) * N⌋₊ : ℝ) / tally A N := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjδ : (j : ℝ) * δ ≤ 2 := by
      have hm2 : (m : ℝ) ≤ 2 / δ := Nat.floor_le (by positivity)
      calc (j : ℝ) * δ ≤ m * δ := by gcongr
        _ ≤ 2 / δ * δ := by gcongr
        _ = 2 := by field_simp
    have hj0 : (0 : ℝ) ≤ j * δ := by positivity
    have ht := hrv (1 + j * δ) (by linarith) (by linarith)
    exact ht (Ioi_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀ + (2 * k) ^ 3 + 2, ?_⟩
  intro x h hx hκx hhx
  have hx1 : 1 ≤ x := by omega
  set x' := x - 1 with hx'
  have hx'N : N₀ ≤ x' := by omega
  have hx'k : (2 * k) ^ 3 ≤ x' := by omega
  obtain ⟨hT1, hT⟩ := hgrow x' hx'k
  have hx'pos : (0 : ℝ) < x' := by exact_mod_cast (show 0 < x' by omega)
  have hxx' : (x : ℝ) = x' + 1 := by
    have : x = x' + 1 := by omega
    rw [this]
    push_cast
    ring
  have hhx' : (h : ℝ) ≤ 2 * x' := by
    have : h ≤ 2 * x' := by omega
    exact_mod_cast this
  have hκx' : 4 * δ * x' ≤ h := by
    have h0 : (0 : ℝ) ≤ x' := hx'pos.le
    nlinarith
  set j : ℕ := ⌊(h : ℝ) / (δ * x')⌋₊ with hj
  have hj_le : (j : ℝ) ≤ (h : ℝ) / (δ * x') := Nat.floor_le (by positivity)
  have hj_ge : (h : ℝ) / (δ * x') - 1 < j := Nat.sub_one_lt_floor _
  have hjm : j ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) hδ0]
    nlinarith
  have hgrid := hN₀ x' hx'N j hjm
  have hjδx : (j : ℝ) * δ * x' ≤ h := by
    calc (j : ℝ) * δ * x' ≤ h / (δ * x') * δ * x' := by gcongr
      _ = h := by field_simp
  have hfl : ⌊(1 + j * δ) * (x' : ℝ)⌋₊ ≤ x' + h := by
    apply Nat.floor_le_of_le
    push_cast
    linarith
  have htm : tally A ⌊(1 + j * δ) * (x' : ℝ)⌋₊ ≤ tally A (x' + h) := tally_mono A hfl
  have hwt := window_add_tally A (h := h) hx1
  set T : ℝ := (tally A x' : ℝ) with hTdef
  have hTpos : (1 : ℝ) ≤ T := by rw [hTdef]; exact_mod_cast hT1
  have hjδ2 : (j : ℝ) * δ ≤ 2 := by
    have : (h : ℝ) / x' ≤ 2 := by rw [div_le_iff₀ hx'pos]; linarith
    calc (j : ℝ) * δ ≤ h / (δ * x') * δ := by gcongr
      _ = h / x' := by field_simp
      _ ≤ 2 := this
  have hroot := cube_root_lower (t := (j : ℝ) * δ) (by positivity) hjδ2
  have hgrid' : ((1 + j * δ) ^ (1 / 3 : ℝ) - δ / 8) * T <
      (tally A ⌊(1 + j * δ) * (x' : ℝ)⌋₊ : ℝ) := by
    rwa [lt_div_iff₀ (by linarith)] at hgrid
  have htm' : (tally A ⌊(1 + j * δ) * (x' : ℝ)⌋₊ : ℝ) ≤ tally A (x' + h) := by
    exact_mod_cast htm
  have hwt' : (window A x h : ℝ) + T = tally A (x' + h) := by
    rw [hTdef]
    exact_mod_cast hwt
  set u : ℝ := 19 / 160 * ((h : ℝ) / x') with hu
  have hjδ' : (h : ℝ) / x' - δ < j * δ := by
    have := hj_ge
    have e : ((h : ℝ) / (δ * x') - 1) * δ = h / x' - δ := by field_simp
    nlinarith
  have hδr : 4 * δ ≤ (h : ℝ) / x' := by rw [le_div_iff₀ hx'pos]; linarith
  have hwu : u * T ≤ window A x h := by
    have hw1 : ((j : ℝ) * δ / 5 - δ / 8) * T ≤ window A x h := by nlinarith
    have hw2 : u ≤ (j : ℝ) * δ / 5 - δ / 8 := by rw [hu]; linarith
    nlinarith
  have hu0 : 0 ≤ u := by positivity
  have hcube : (x' : ℝ) / (8 * k ^ 3) ≤ T ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    calc (x' : ℝ) ≤ (2 * k * tally A x' : ℝ) ^ 3 := hT
      _ = T ^ 3 * (8 * k ^ 3) := by rw [hTdef]; ring
  have hx'x : (x' : ℝ) ≤ x := by rw [hxx']; linarith
  calc (19 / (320 * k)) ^ 3 * (h : ℝ) ^ 3 = u ^ 3 * x' ^ 2 * (x' / (8 * k ^ 3)) := by
        rw [hu]
        field_simp
        ring
    _ ≤ u ^ 3 * x' ^ 2 * T ^ 3 := by gcongr
    _ = (u * T) ^ 3 * x' ^ 2 := by ring
    _ ≤ (window A x h : ℝ) ^ 3 * x' ^ 2 := by gcongr
    _ ≤ (window A x h : ℝ) ^ 3 * (x : ℝ) ^ 2 := by gcongr

end Regular

#print axioms pair_window
#print axioms no_uniform_regularity
#print axioms regularly_varying

end Erdos41
