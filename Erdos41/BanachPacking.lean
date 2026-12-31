module

public import Erdos41.Finite

/-! Uniform upper Banach density zero of well-spaced dyadic scales in any `B₃` set.
This formalizes the discrete step-density energy increment from `PACKING.md`
with an explicit threshold `T₀` independent of `A` and the starting exponent `N₀`. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset
open scoped Classical

/-- Dyadic shell `n` (scale `X = 2^n`) holds at least `X^(1/3) / b` elements of `A`
in `[X, 2X)` at mutual distance at least `X^(2/3) / g` (in cubed form). -/
def GoodShell (A : Set ℕ) (b g n : ℕ) : Prop :=
  ∃ S : Finset ℕ,
    (∀ x ∈ S, x ∈ A ∧ 2 ^ n ≤ x ∧ x < 2 * 2 ^ n) ∧
    2 ^ n ≤ (b * S.card) ^ 3 ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → (2 ^ n) ^ 2 ≤ (g * (y - x)) ^ 3

/-- Number of elements of `S` in the `i`-th dyadic subcell of `[2^n, 2^(n+1))` at depth `k`. -/
def cellCount (S : Finset ℕ) (n k i : ℕ) : ℕ :=
  (S.filter fun x ↦ (x - 2 ^ n) / 2 ^ (n - k) = i).card

/-- Normalized `L²` energy of the depth-`k` dyadic histogram of `S`. -/
def cellEnergy (S : Finset ℕ) (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / (S.card : ℝ) ^ 2 * ∑ i ∈ range (2 ^ k), (cellCount S n k i : ℝ) ^ 2

/-- Depth-`k` step density evaluated on the depth-`l` grid (zero outside `[0, 2^l)`). -/
def gridVal (S : Finset ℕ) (n k l j : ℕ) : ℝ :=
  if j < 2 ^ l then (2 : ℝ) ^ k / (S.card : ℝ) * (cellCount S n k (j / 2 ^ (l - k)) : ℝ) else 0

private theorem cell_maps_to {S : Finset ℕ} {n k : ℕ}
    (hS : ∀ x ∈ S, 2 ^ n ≤ x ∧ x < 2 * 2 ^ n) (hk : k ≤ n) :
    Set.MapsTo (fun x ↦ (x - 2 ^ n) / 2 ^ (n - k)) (↑S : Set ℕ) (↑(range (2 ^ k)) : Set ℕ) := by
  intro x hx
  have ⟨h1, h2⟩ := hS x (mem_coe.mp hx)
  rw [mem_coe, mem_range]
  refine (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) (n - k))).mpr ?_
  have hmul : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  rw [hmul]
  omega

private theorem cellCount_sum {S : Finset ℕ} {n k : ℕ}
    (hS : ∀ x ∈ S, 2 ^ n ≤ x ∧ x < 2 * 2 ^ n) (hk : k ≤ n) :
    ∑ i ∈ range (2 ^ k), cellCount S n k i = S.card :=
  (card_eq_sum_card_fiberwise (cell_maps_to hS hk)).symm

private theorem cellEnergy_zero {S : Finset ℕ} {n : ℕ}
    (hS : ∀ x ∈ S, 2 ^ n ≤ x ∧ x < 2 * 2 ^ n) (hpos : 0 < S.card) :
    cellEnergy S n 0 = 1 := by
  unfold cellEnergy
  have hc : cellCount S n 0 0 = S.card := by
    have := cellCount_sum hS (Nat.zero_le n)
    simpa using this
  simp only [pow_zero, one_div, Finset.range_one, sum_singleton, hc]
  have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hne]

private theorem cellCount_refine {S : Finset ℕ} {n k l i : ℕ}
    (hkl : k ≤ l) (hln : l ≤ n) :
    cellCount S n k i = ∑ r ∈ range (2 ^ (l - k)), cellCount S n l (i * 2 ^ (l - k) + r) := by
  classical
  let f (x : ℕ) := (x - 2 ^ n) / 2 ^ (n - l)
  let B := 2 ^ (l - k)
  have hB_pos : 0 < B := pow_pos (by decide) (l - k)
  have hdiv (x : ℕ) : (x - 2 ^ n) / 2 ^ (n - k) = f x / B := by
    dsimp [f, B]
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    omega
  let T := S.filter fun x ↦ (x - 2 ^ n) / 2 ^ (n - k) = i
  let R := (range B).image fun r ↦ i * B + r
  have hmaps : Set.MapsTo f (↑T : Set ℕ) (↑R : Set ℕ) := by
    intro x hx
    obtain ⟨_, he⟩ := mem_filter.mp (mem_coe.mp hx)
    rw [hdiv] at he
    have hdm := Nat.div_add_mod (f x) B
    have hml := Nat.mod_lt (f x) hB_pos
    rw [mem_coe, mem_image]
    exact ⟨f x % B, mem_range.mpr hml, by rw [he, mul_comm B i] at hdm; exact hdm⟩
  have hsum : ∑ j ∈ R, (T.filter fun x ↦ f x = j).card = T.card :=
    (card_eq_sum_card_fiberwise hmaps).symm
  have hcard_eq : cellCount S n k i = ∑ j ∈ R, (T.filter fun x ↦ f x = j).card := hsum.symm
  rw [hcard_eq]
  rw [sum_image (by intro r₁ _ r₂ _ he; dsimp at he; omega)]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < B := mem_range.mp hr
  congr 1
  ext x
  simp only [T, mem_filter]
  constructor
  · rintro ⟨⟨hxS, _⟩, hfx⟩
    exact ⟨hxS, hfx⟩
  · rintro ⟨hxS, hfx⟩
    refine ⟨⟨hxS, ?_⟩, hfx⟩
    rw [hdiv]
    change (x - 2 ^ n) / 2 ^ (n - l) / B = i
    rw [hfx]
    dsimp [B] at hr_lt ⊢
    exact Nat.div_eq_of_lt_le (Nat.le_add_right ..)
      (by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hr_lt _)

private theorem sum_range_mul_blocks {α : Type*} [AddCommMonoid α] (a b : ℕ) (g : ℕ → α) :
    ∑ j ∈ range (a * b), g j = ∑ i ∈ range a, ∑ r ∈ range b, g (i * b + r) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem avg_gridVal_sq {S : Finset ℕ} {n k l : ℕ} (hkl : k ≤ l) :
    (1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n k l j ^ 2 = cellEnergy S n k := by
  have hmul : 2 ^ k * 2 ^ (l - k) = 2 ^ l := by rw [← pow_add]; congr 1; omega
  have hinner : ∑ j ∈ range (2 ^ l), gridVal S n k l j ^ 2 =
      (2 : ℝ) ^ (l - k) * ((2 : ℝ) ^ k / (S.card : ℝ)) ^ 2 *
      ∑ i ∈ range (2 ^ k), (cellCount S n k i : ℝ) ^ 2 := by
    rw [← hmul, sum_range_mul_blocks (2 ^ k) (2 ^ (l - k))]
    have hrhs : (2 : ℝ) ^ (l - k) * ((2 : ℝ) ^ k / (S.card : ℝ)) ^ 2 *
        ∑ i ∈ range (2 ^ k), (cellCount S n k i : ℝ) ^ 2 =
        ∑ i ∈ range (2 ^ k), (2 : ℝ) ^ (l - k) *
          (((2 : ℝ) ^ k / (S.card : ℝ)) ^ 2 * (cellCount S n k i : ℝ) ^ 2) := by
      rw [mul_assoc, mul_sum, mul_sum]
    rw [hrhs]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < 2 ^ k := mem_range.mp hi
    have hterm (r : ℕ) (hr : r ∈ range (2 ^ (l - k))) :
        gridVal S n k l (i * 2 ^ (l - k) + r) ^ 2 =
        ((2 : ℝ) ^ k / (S.card : ℝ)) ^ 2 * (cellCount S n k i : ℝ) ^ 2 := by
      have hr_lt := mem_range.mp hr
      have hpos_B : 0 < 2 ^ (l - k) := pow_pos (by decide) _
      have hj_lt : i * 2 ^ (l - k) + r < 2 ^ l := by
        rw [← hmul]
        have : i + 1 ≤ 2 ^ k := by omega
        exact (by nlinarith only [this, hr_lt, hpos_B] : i * 2 ^ (l - k) + r < 2 ^ k * 2 ^ (l - k))
      have hq : (i * 2 ^ (l - k) + r) / 2 ^ (l - k) = i :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
      simp only [gridVal, ite_eq_left hj_lt, hq, mul_pow]
    calc
      ∑ r ∈ range (2 ^ (l - k)), gridVal S n k l (i * 2 ^ (l - k) + r) ^ 2
          = ∑ _ ∈ range (2 ^ (l - k)),
              ((2 : ℝ) ^ k / (S.card : ℝ)) ^ 2 * (cellCount S n k i : ℝ) ^ 2 :=
            sum_congr rfl hterm
      _ = (2 : ℝ) ^ (l - k) * (((2 : ℝ) ^ k / (S.card : ℝ)) ^ 2 *
            (cellCount S n k i : ℝ) ^ 2) := by simp
  rw [hinner]
  unfold cellEnergy
  have hpow : (2 : ℝ) ^ l = (2 : ℝ) ^ k * (2 : ℝ) ^ (l - k) := by
    rw [← pow_add]; congr 1; omega
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2lk : (2 : ℝ) ^ (l - k) ≠ 0 := by positivity
  rw [hpow]
  field_simp [h2k, h2lk]

private theorem avg_gridVal_mul_fine {S : Finset ℕ} {n k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n) :
    (1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n k l j * gridVal S n l l j =
    cellEnergy S n k := by
  have hmul : 2 ^ k * 2 ^ (l - k) = 2 ^ l := by rw [← pow_add]; congr 1; omega
  have hinner : ∑ j ∈ range (2 ^ l), gridVal S n k l j * gridVal S n l l j =
      (2 : ℝ) ^ k / (S.card : ℝ) * (2 : ℝ) ^ l / (S.card : ℝ) *
      ∑ i ∈ range (2 ^ k), (cellCount S n k i : ℝ) ^ 2 := by
    rw [← hmul, sum_range_mul_blocks, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < 2 ^ k := mem_range.mp hi
    have hpos_B : 0 < 2 ^ (l - k) := pow_pos (by decide) _
    have hterm (r : ℕ) (hr : r ∈ range (2 ^ (l - k))) :
        gridVal S n k l (i * 2 ^ (l - k) + r) * gridVal S n l l (i * 2 ^ (l - k) + r) =
        (2 : ℝ) ^ k / (S.card : ℝ) * (2 : ℝ) ^ l / (S.card : ℝ) *
          (cellCount S n k i : ℝ) * (cellCount S n l (i * 2 ^ (l - k) + r) : ℝ) := by
      have hr_lt := mem_range.mp hr
      have hj_lt : i * 2 ^ (l - k) + r < 2 ^ l := by
        rw [← hmul]; nlinarith only [hi_lt, hr_lt, hpos_B]
      have hq : (i * 2 ^ (l - k) + r) / 2 ^ (l - k) = i :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
      simp only [gridVal, ite_eq_left hj_lt, hq, Nat.sub_self, pow_zero, Nat.div_one]
      ring
    have href : (∑ r ∈ range (2 ^ (l - k)), (cellCount S n l (i * 2 ^ (l - k) + r) : ℝ)) =
        (cellCount S n k i : ℝ) := by
      exact_mod_cast (cellCount_refine hkl hln (S := S) (i := i)).symm
    calc
      ∑ r ∈ range (2 ^ (l - k)),
          gridVal S n k l (i * 2 ^ (l - k) + r) * gridVal S n l l (i * 2 ^ (l - k) + r)
          = ∑ r ∈ range (2 ^ (l - k)),
              ((2 : ℝ) ^ k / (S.card : ℝ) * (2 : ℝ) ^ l / (S.card : ℝ) *
                (cellCount S n k i : ℝ)) *
                (cellCount S n l (i * 2 ^ (l - k) + r) : ℝ) := sum_congr rfl hterm
      _ = ((2 : ℝ) ^ k / (S.card : ℝ) * (2 : ℝ) ^ l / (S.card : ℝ) *
            (cellCount S n k i : ℝ)) *
            ∑ r ∈ range (2 ^ (l - k)), (cellCount S n l (i * 2 ^ (l - k) + r) : ℝ) := by
          rw [← mul_sum]
      _ = (2 : ℝ) ^ k / (S.card : ℝ) * (2 : ℝ) ^ l / (S.card : ℝ) *
            (cellCount S n k i : ℝ) ^ 2 := by rw [href]; ring
  rw [hinner]
  unfold cellEnergy
  have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
  field_simp [h2l]

private theorem cellEnergy_diff_sq {S : Finset ℕ} {n k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n) :
    (1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), (gridVal S n l l j - gridVal S n k l j) ^ 2 =
    cellEnergy S n l - cellEnergy S n k := by
  have hexp : ∑ j ∈ range (2 ^ l), (gridVal S n l l j - gridVal S n k l j) ^ 2 =
      (∑ j ∈ range (2 ^ l), gridVal S n l l j ^ 2) -
      2 * (∑ j ∈ range (2 ^ l), gridVal S n k l j * gridVal S n l l j) +
      ∑ j ∈ range (2 ^ l), gridVal S n k l j ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  rw [hexp, mul_add, mul_sub]
  have hmid : (1 / (2 : ℝ) ^ l) *
      (2 * ∑ j ∈ range (2 ^ l), gridVal S n k l j * gridVal S n l l j) =
      2 * ((1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n k l j * gridVal S n l l j) := by
    ring
  rw [hmid, avg_gridVal_sq (le_refl l), avg_gridVal_mul_fine hkl hln, avg_gridVal_sq hkl]
  ring

private theorem cellEnergy_mono {S : Finset ℕ} {n k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n) :
    cellEnergy S n k ≤ cellEnergy S n l := by
  have hnn : 0 ≤ (1 / (2 : ℝ) ^ l) *
      ∑ j ∈ range (2 ^ l), (gridVal S n l l j - gridVal S n k l j) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [cellEnergy_diff_sq (S := S) hkl hln]

/-- Any `m ≥ 2` elements in `[a, a + W)` contain a pair at distance `< W / (m - 1)`. -/
private theorem exists_close_pair : ∀ (m : ℕ) (T : Finset ℕ) (a W : ℕ),
    T.card = m → 2 ≤ m → (∀ x ∈ T, a ≤ x ∧ x < a + W) →
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ (m - 1) * (y - x) < W := by
  intro m
  induction m with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro T a W hcard hge hT
    have hne : T.Nonempty := card_pos.mp (by omega)
    let x₀ := T.min' hne
    have hx₀ : x₀ ∈ T := min'_mem T hne
    let T' := T.erase x₀
    have hT'_card : T'.card = k := by rw [card_erase_of_mem hx₀, hcard]; omega
    have hT'_ne : T'.Nonempty := card_pos.mp (by omega)
    let y₀ := T'.min' hT'_ne
    have hy₀' : y₀ ∈ T' := min'_mem T' hT'_ne
    have hy₀ : y₀ ∈ T := mem_of_mem_erase hy₀'
    have hxy : x₀ < y₀ := lt_of_le_of_ne (min'_le T y₀ hy₀) (ne_of_mem_erase hy₀').symm
    let d := y₀ - x₀
    by_cases hgood : k * d < W
    · exact ⟨x₀, hx₀, y₀, hy₀, hxy, by simpa using hgood⟩
    · by_cases hk1 : k = 1
      · exfalso
        have ⟨ha0, _⟩ := hT x₀ hx₀
        have ⟨_, hby⟩ := hT y₀ hy₀
        have : d < W := by dsimp [d]; omega
        rw [hk1, one_mul] at hgood
        exact hgood this
      · have hge' : 2 ≤ k := by omega
        have ⟨ha0, _⟩ := hT x₀ hx₀
        have ⟨_, hby⟩ := hT y₀ hy₀
        have hd_le_W : d < W := by dsimp [d]; omega
        let W' := W - d
        have hT'_in : ∀ z ∈ T', y₀ ≤ z ∧ z < y₀ + W' := by
          intro z hz
          have hz_le := min'_le T' z hz
          have ⟨_, hz_hi⟩ := hT z (mem_of_mem_erase hz)
          exact ⟨hz_le, by dsimp [W', d]; omega⟩
        obtain ⟨x, hx, y, hy, hlt, hsmall⟩ := ih T' y₀ W' hT'_card hge' hT'_in
        refine ⟨x, mem_of_mem_erase hx, y, mem_of_mem_erase hy, hlt, ?_⟩
        have h1 : k * ((k - 1) * (y - x)) < k * W' := Nat.mul_lt_mul_of_pos_left hsmall (by omega)
        have h2 : k * W' ≤ (k - 1) * W := by
          dsimp [W']
          have hkd : W ≤ k * d := not_lt.mp hgood
          have : k * (W - d) + k * d = k * W := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hd_le_W.le]
          have : (k - 1) * W + W = k * W := by
            have : (k - 1) + 1 = k := by omega
            calc (k - 1) * W + W = ((k - 1) + 1) * W := by ring
              _ = k * W := by rw [this]
          omega
        have h3 : (k - 1) * (k * (y - x)) < (k - 1) * W := by
          calc
            (k - 1) * (k * (y - x)) = k * ((k - 1) * (y - x)) := by ring
            _ < k * W' := h1
            _ ≤ (k - 1) * W := h2
        simpa using Nat.lt_of_mul_lt_mul_left h3

private theorem cellEnergy_upper_of_good {A : Set ℕ} {b g n K : ℕ}
    (_hb : 1 ≤ b) (hg : 1 ≤ g) (hnK : 3 * K ≤ n) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ∈ A ∧ 2 ^ n ≤ x ∧ x < 2 * 2 ^ n)
    (hmass : 2 ^ n ≤ (b * S.card) ^ 3)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → (2 ^ n) ^ 2 ≤ (g * (y - x)) ^ 3) :
    cellEnergy S n K ≤ 2 * (b : ℝ) * g := by
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hz : S.card = 0 := by omega
    rw [hz] at hmass
    simp at hmass
  have h2K_le : 2 ^ K ≤ b * S.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      (2 ^ K) ^ 3 = 2 ^ (3 * K) := by rw [← pow_mul, mul_comm K 3]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hnK
      _ ≤ (b * S.card) ^ 3 := hmass
  have h2K_le_bg : 2 ^ K ≤ b * g * S.card := by
    have := Nat.mul_le_mul_left (b * S.card) hg
    nlinarith only [h2K_le, this]
  have hcell (i : ℕ) : 2 ^ K * cellCount S n K i ≤ 2 * b * g * S.card := by
    let T := S.filter fun x ↦ (x - 2 ^ n) / 2 ^ (n - K) = i
    change 2 ^ K * T.card ≤ 2 * b * g * S.card
    by_cases hle1 : T.card ≤ 1
    · calc
        2 ^ K * T.card ≤ 2 ^ K * 1 := Nat.mul_le_mul_left _ hle1
        _ = 2 ^ K := mul_one _
        _ ≤ b * g * S.card := h2K_le_bg
        _ ≤ 2 * (b * g * S.card) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * b * g * S.card := by ring
    · have hge2 : 2 ≤ T.card := by omega
      let W := 2 ^ (n - K)
      have hW_pos : 0 < W := pow_pos (by decide) _
      have hmul : 2 ^ K * W = 2 ^ n := by rw [← pow_add]; congr 1; omega
      have hT_in : ∀ x ∈ T, 2 ^ n + i * W ≤ x ∧ x < (2 ^ n + i * W) + W := by
        intro x hx
        obtain ⟨hxS, he⟩ := mem_filter.mp hx
        have ⟨hx1, _⟩ := hS x hxS
        have hdm := Nat.div_add_mod (x - 2 ^ n) W
        have hml := Nat.mod_lt (x - 2 ^ n) hW_pos
        rw [he, mul_comm W i] at hdm
        exact ⟨by omega, by omega⟩
      obtain ⟨x, hx, y, hy, hlt, hsmall⟩ := exists_close_pair T.card T (2 ^ n + i * W) W rfl hge2 hT_in
      have hsp := hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hlt
      have hsub : 2 ^ K * (T.card - 1) ≤ b * g * S.card := by
        apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
        apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos (by decide : 0 < 2) n) 2)
        calc
          (2 ^ K * (T.card - 1)) ^ 3 * (2 ^ n) ^ 2
              ≤ (2 ^ K * (T.card - 1)) ^ 3 * (g * (y - x)) ^ 3 :=
                Nat.mul_le_mul_left _ hsp
          _ = (g * (2 ^ K * ((T.card - 1) * (y - x)))) ^ 3 := by ring
          _ ≤ (g * (2 ^ K * W)) ^ 3 :=
                Nat.pow_le_pow_left (Nat.mul_le_mul_left g (Nat.mul_le_mul_left _ hsmall.le)) 3
          _ = g ^ 3 * (2 ^ n) ^ 3 := by rw [hmul]; ring
          _ = g ^ 3 * 2 ^ n * (2 ^ n) ^ 2 := by ring
          _ ≤ g ^ 3 * (b * S.card) ^ 3 * (2 ^ n) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmass)
          _ = (b * g * S.card) ^ 3 * (2 ^ n) ^ 2 := by ring
      have : T.card = (T.card - 1) + 1 := by omega
      rw [this, Nat.mul_add, mul_one]
      nlinarith only [hsub, h2K_le_bg]
  unfold cellEnergy
  have hS_r : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
  have hsum : ∑ i ∈ range (2 ^ K), cellCount S n K i = S.card :=
    cellCount_sum (fun x hx ↦ ⟨(hS x hx).2.1, (hS x hx).2.2⟩) (by omega)
  have hsum_sq : (2 : ℝ) ^ K * ∑ i ∈ range (2 ^ K), (cellCount S n K i : ℝ) ^ 2 ≤
      2 * (b : ℝ) * g * (S.card : ℝ) ^ 2 := by
    rw [mul_sum]
    calc
      ∑ i ∈ range (2 ^ K), (2 : ℝ) ^ K * (cellCount S n K i : ℝ) ^ 2
          ≤ ∑ i ∈ range (2 ^ K), (2 * (b : ℝ) * g * (S.card : ℝ)) * (cellCount S n K i : ℝ) := by
            refine sum_le_sum fun i _ ↦ ?_
            have hc : (2 : ℝ) ^ K * (cellCount S n K i : ℝ) ≤ 2 * (b : ℝ) * g * (S.card : ℝ) := by
              exact_mod_cast hcell i
            have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (cellCount S n K i))
            linarith
      _ = (2 * (b : ℝ) * g * (S.card : ℝ)) * ∑ i ∈ range (2 ^ K), (cellCount S n K i : ℝ) := by
            rw [← mul_sum]
      _ = 2 * (b : ℝ) * g * (S.card : ℝ) ^ 2 := by
            have : (∑ i ∈ range (2 ^ K), (cellCount S n K i : ℝ)) = (S.card : ℝ) := by
              exact_mod_cast hsum
            rw [this]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hS_r 2)]
  exact hsum_sq

private theorem shift_overlap_fifth {S : Finset ℕ} {n u l q : ℕ}
    (hul : u ≤ l) (hln : l ≤ n)
    (hflat : cellEnergy S n l ≤ (17 / 16 : ℝ) * cellEnergy S n u)
    (hq : 4 * q ≤ 2 ^ (l - u)) :
    (1 / 5 : ℝ) * cellEnergy S n u ≤
      (1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n l l j * gridVal S n l l (j + q) := by
  have hmul : 2 ^ u * 2 ^ (l - u) = 2 ^ l := by rw [← pow_add]; congr 1; omega
  let B := 2 ^ (l - u)
  have hB_pos : 0 < B := pow_pos (by decide) _
  have hq_le_B : q ≤ B := by dsimp [B]; omega
  -- Step 1: coarse self-overlap ≥ (3/4) * E_u
  have hcoarse : (3 / 4 : ℝ) * cellEnergy S n u ≤
      (1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n u l j * gridVal S n u l (j + q) := by
    have hinner : ∑ i ∈ range (2 ^ u), ((B - q : ℕ) : ℝ) *
        ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u i : ℝ)) ^ 2 ≤
        ∑ j ∈ range (2 ^ l), gridVal S n u l j * gridVal S n u l (j + q) := by
      rw [← hmul, sum_range_mul_blocks]
      refine sum_le_sum fun i hi ↦ ?_
      have hi_lt := mem_range.mp hi
      calc
        ((B - q : ℕ) : ℝ) * ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u i : ℝ)) ^ 2
            = ∑ _ ∈ range (B - q),
                ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u i : ℝ)) ^ 2 := by simp
        _ = ∑ r ∈ range (B - q),
              gridVal S n u l (i * B + r) * gridVal S n u l (i * B + r + q) := by
            refine sum_congr rfl fun r hr ↦ ?_
            have hr_lt := mem_range.mp hr
            have hj1 : i * B + r < 2 ^ l := by
              have hi1 : i + 1 ≤ 2 ^ u := hi_lt
              rw [← hmul]; change i * B + r < 2 ^ u * B
              calc i * B + r < i * B + B := by omega
                _ = (i + 1) * B := by ring
                _ ≤ 2 ^ u * B := Nat.mul_le_mul_right B hi1
            have hj2 : i * B + r + q < 2 ^ l := by
              have hi1 : i + 1 ≤ 2 ^ u := hi_lt
              rw [← hmul]; change i * B + r + q < 2 ^ u * B
              calc i * B + r + q < i * B + B := by omega
                _ = (i + 1) * B := by ring
                _ ≤ 2 ^ u * B := Nat.mul_le_mul_right B hi1
            have hdiv1 : (i * B + r) / B = i :=
              Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
            have hdiv2 : (i * B + r + q) / B = i :=
              Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
            simp only [gridVal, ite_eq_left hj1, ite_eq_left hj2]
            change _ = ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u ((i * B + r) / B) : ℝ)) *
              ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u ((i * B + r + q) / B) : ℝ))
            rw [hdiv1, hdiv2, pow_two]
        _ ≤ ∑ r ∈ range B, gridVal S n u l (i * B + r) * gridVal S n u l (i * B + r + q) :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ by
              unfold gridVal; split_ifs <;> positivity
    have hBq : (3 / 4 : ℝ) * (B : ℝ) ≤ ((B - q : ℕ) : ℝ) := by
      have : 3 * B ≤ 4 * (B - q) := by dsimp [B]; omega
      have hcast : (3 : ℝ) * B ≤ 4 * ((B - q : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hcoeff : (3 / 4 : ℝ) * cellEnergy S n u =
        (1 / (2 : ℝ) ^ l) * ∑ i ∈ range (2 ^ u), ((3 / 4 : ℝ) * (B : ℝ)) *
          ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u i : ℝ)) ^ 2 := by
      rw [← mul_sum]
      unfold cellEnergy
      have hpow : (2 : ℝ) ^ l = (2 : ℝ) ^ u * (B : ℝ) := by
        dsimp [B]; push_cast; rw [← pow_add]; congr 1; omega
      have hsum_eq : ∑ i ∈ range (2 ^ u),
          ((2 : ℝ) ^ u / (S.card : ℝ) * (cellCount S n u i : ℝ)) ^ 2 =
          ((2 : ℝ) ^ u / (S.card : ℝ)) ^ 2 * ∑ i ∈ range (2 ^ u), (cellCount S n u i : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq, hpow]
      have h2u : (2 : ℝ) ^ u ≠ 0 := by positivity
      have hBr : (B : ℝ) ≠ 0 := by positivity
      field_simp [h2u, hBr]
    rw [hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right hBq (sq_nonneg _)).trans hinner
  -- Step 2: AM-GM error bound replacing f_u by f_l in both factors
  have hamgm (a b : ℝ) : a * b ≤ 2 * a ^ 2 + b ^ 2 / 8 := by
    nlinarith only [sq_nonneg (4 * a - b)]
  have hshift_le (g : ℕ → ℝ) (h0 : ∀ j, 2 ^ l ≤ j → g j = 0) :
      ∑ j ∈ range (2 ^ l), g (j + q) ^ 2 ≤ ∑ j ∈ range (2 ^ l), g j ^ 2 := by
    have h1 : ∑ j ∈ range (2 ^ l), g (j + q) ^ 2 =
        ∑ j ∈ (range (2 ^ l)).image (· + q), g j ^ 2 := by
      rw [sum_image (by intro a _ b _ he; dsimp at he; omega)]
    rw [h1]
    have hsub : ∑ j ∈ ((range (2 ^ l)).image (· + q)).filter (· < 2 ^ l), g j ^ 2 =
        ∑ j ∈ (range (2 ^ l)).image (· + q), g j ^ 2 := by
      refine sum_subset (filter_subset ..) fun j hj hnot ↦ ?_
      have hge : 2 ^ l ≤ j := by
        have : ¬ j < 2 ^ l := fun hlt ↦ hnot (mem_filter.mpr ⟨hj, hlt⟩)
        omega
      simp [h0 j hge]
    rw [← hsub]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2) fun _ _ _ ↦ sq_nonneg _
  have hdiff_pt (j : ℕ) :
      gridVal S n u l j * gridVal S n u l (j + q) -
      gridVal S n l l j * gridVal S n l l (j + q) ≤
      2 * (gridVal S n l l j - gridVal S n u l j) ^ 2 +
      gridVal S n u l (j + q) ^ 2 / 8 +
      gridVal S n l l j ^ 2 / 8 +
      2 * (gridVal S n l l (j + q) - gridVal S n u l (j + q)) ^ 2 := by
    have h1 := hamgm (gridVal S n u l j - gridVal S n l l j) (gridVal S n u l (j + q))
    have h2 := hamgm (gridVal S n u l (j + q) - gridVal S n l l (j + q)) (gridVal S n l l j)
    linarith
  have herr_sum := sum_le_sum (s := range (2 ^ l)) fun j _ ↦ hdiff_pt j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul] at herr_sum
  have hg_zero (k : ℕ) (j : ℕ) (hj : 2 ^ l ≤ j) : gridVal S n k l j = 0 := by
    simp [gridVal, not_lt.mpr hj]
  have hs1 := hshift_le (gridVal S n u l) (hg_zero u)
  have hs2 := hshift_le (fun j ↦ gridVal S n l l j - gridVal S n u l j)
    (fun j hj ↦ by simp [hg_zero l j hj, hg_zero u j hj])
  have havg_err : (1 / (2 : ℝ) ^ l) *
      (∑ j ∈ range (2 ^ l), gridVal S n u l j * gridVal S n u l (j + q) -
       ∑ j ∈ range (2 ^ l), gridVal S n l l j * gridVal S n l l (j + q)) ≤
      4 * (cellEnergy S n l - cellEnergy S n u) + cellEnergy S n u / 8 + cellEnergy S n l / 8 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith only [herr_sum, hs1, hs2] :
        (∑ j ∈ range (2 ^ l), gridVal S n u l j * gridVal S n u l (j + q) -
         ∑ j ∈ range (2 ^ l), gridVal S n l l j * gridVal S n l l (j + q)) ≤
        4 * ∑ j ∈ range (2 ^ l), (gridVal S n l l j - gridVal S n u l j) ^ 2 +
        (∑ j ∈ range (2 ^ l), gridVal S n u l j ^ 2) / 8 +
        (∑ j ∈ range (2 ^ l), gridVal S n l l j ^ 2) / 8)
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ l)
    have h2 : (1 / (2 : ℝ) ^ l) *
        (4 * ∑ j ∈ range (2 ^ l), (gridVal S n l l j - gridVal S n u l j) ^ 2 +
         (∑ j ∈ range (2 ^ l), gridVal S n u l j ^ 2) / 8 +
         (∑ j ∈ range (2 ^ l), gridVal S n l l j ^ 2) / 8) =
        4 * ((1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), (gridVal S n l l j - gridVal S n u l j) ^ 2) +
        ((1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n u l j ^ 2) / 8 +
        ((1 / (2 : ℝ) ^ l) * ∑ j ∈ range (2 ^ l), gridVal S n l l j ^ 2) / 8 := by ring
    rw [h2, cellEnergy_diff_sq hul hln, avg_gridVal_sq hul, avg_gridVal_sq (le_refl l)] at h1
    exact h1
  have hEu_nn : 0 ≤ cellEnergy S n u :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [hcoarse, havg_err, hflat, hEu_nn]

private def Rstep (J e u : ℕ) : ℕ := 8 * J * (u + 3) * e

private def Lstep (b e u R : ℕ) : ℕ := 96 * 2 ^ (u + 3 + R) * b ^ 3 * e

private def uSeq (b e J : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let u := uSeq b e J j
    let R := Rstep J e u
    u + R + 5 + Lstep b e u R

private theorem uSeq_mono (b e J : ℕ) : Monotone (uSeq b e J) :=
  monotone_nat_of_le_succ fun j ↦ by
    dsimp [uSeq]
    omega

private theorem uSeq_pos_succ {b e J : ℕ} (hb : 1 ≤ b) (he : 1 ≤ e) (j : ℕ) :
    uSeq b e J j + Rstep J e (uSeq b e J j) + 5 < uSeq b e J (j + 1) := by
  dsimp [uSeq, Lstep]
  have h1 : 1 ≤ 2 ^ (uSeq b e J j + 3 + Rstep J e (uSeq b e J j)) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ b ^ 3 := Nat.one_le_pow _ _ hb
  have h3 : 0 < 96 * 2 ^ (uSeq b e J j + 3 + Rstep J e (uSeq b e J j)) * b ^ 3 * e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) h2) he
  omega

/-- Standalone helper: convert a flat energy bound into a count of shifted pairs `(b, c)`. -/
private theorem cellCount_shift_pairs {S : Finset ℕ} {n u l lmax a : ℕ}
    (hS : ∀ x ∈ S, 2 ^ n ≤ x ∧ x < 2 * 2 ^ n) (hpos : 0 < S.card)
    (hul : u ≤ l) (hll : l ≤ lmax) (hlmax : lmax ≤ n)
    (hflat : cellEnergy S n lmax ≤ (17 / 16 : ℝ) * cellEnergy S n u)
    (ha_ub : a < 2 ^ (n - u - 2)) (h2h_lt : 2 * 2 ^ (n - l) < a)
    (hlu : u + 2 ≤ l) (hl_le_n : l ≤ n) :
    (1 / 5 : ℝ) * (S.card : ℝ) ^ 2 / (2 : ℝ) ^ l ≤
    ((S ×ˢ S).filter fun bc ↦
      a < bc.1 ∧ bc.1 < bc.2 ∧
      bc.1 + a < bc.2 + 2 * 2 ^ (n - l) ∧
      bc.2 + 2 * 2 ^ (n - l) < bc.1 + a + 4 * 2 ^ (n - l)).card := by
  let h := 2 ^ (n - l)
  have hh_pos : 0 < h := pow_pos (by decide) _
  let q := a / h
  have hq_bd : 4 * q ≤ 2 ^ (l - u) := by
    have h1 : q * h ≤ a := Nat.div_mul_le_self a h
    have h2 : 2 ^ (n - u - 2) = 2 ^ (l - u - 2) * h := by
      dsimp [h]; rw [← pow_add]; congr 1; omega
    have h3 : q < 2 ^ (l - u - 2) := by
      rw [h2] at ha_ub; nlinarith only [h1, ha_ub, hh_pos]
    have h4 : 4 * 2 ^ (l - u - 2) = 2 ^ (l - u) := by
      calc 4 * 2 ^ (l - u - 2) = 2 ^ 2 * 2 ^ (l - u - 2) := by norm_num
        _ = 2 ^ (l - u) := by rw [← pow_add]; congr 1; omega
    have := Nat.mul_le_mul_left 4 h3.le
    omega
  have hflat_l : cellEnergy S n l ≤ (17 / 16 : ℝ) * cellEnergy S n u :=
    (cellEnergy_mono hll hlmax).trans hflat
  have hov := shift_overlap_fifth (S := S) hul hl_le_n hflat_l hq_bd
  have hEu_ge1 : 1 ≤ cellEnergy S n u := by
    have := cellEnergy_mono (S := S) (n := n) (Nat.zero_le u) (by omega)
    rwa [cellEnergy_zero hS hpos] at this
  have hsum_eq : (1 / (2 : ℝ) ^ l) *
      ∑ i ∈ range (2 ^ l), gridVal S n l l i * gridVal S n l l (i + q) =
      (2 : ℝ) ^ l / (S.card : ℝ) ^ 2 *
      ∑ i ∈ range (2 ^ l), (cellCount S n l i : ℝ) * (cellCount S n l (i + q) : ℝ) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_lt := mem_range.mp hi
    by_cases hiq : i + q < 2 ^ l
    · simp only [gridVal, ite_eq_left hi_lt, ite_eq_left hiq, Nat.sub_self, pow_zero, Nat.div_one]
      have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp [h2l]
    · have hc0 : cellCount S n l (i + q) = 0 := by
        unfold cellCount
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx he ↦ ?_)
        have hlt := mem_range.mp (cell_maps_to hS hl_le_n hx)
        change (x - 2 ^ n) / 2 ^ (n - l) < 2 ^ l at hlt
        change (x - 2 ^ n) / 2 ^ (n - l) = i + q at he
        omega
      simp only [gridVal, ite_eq_left hi_lt, ite_eq_right hiq, hc0, Nat.cast_zero, mul_zero]
  have hpair_ge : (1 / 5 : ℝ) * (S.card : ℝ) ^ 2 / (2 : ℝ) ^ l ≤
      ∑ i ∈ range (2 ^ l), (cellCount S n l i : ℝ) * (cellCount S n l (i + q) : ℝ) := by
    have h1 : (1 / 5 : ℝ) ≤ (2 : ℝ) ^ l / (S.card : ℝ) ^ 2 *
        ∑ i ∈ range (2 ^ l), (cellCount S n l i : ℝ) * (cellCount S n l (i + q) : ℝ) := by
      rw [← hsum_eq]; linarith
    have hSr : (0 : ℝ) < S.card := Nat.cast_pos.mpr hpos
    have h2lr : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    rw [div_le_iff₀ h2lr]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ 2)
    have hcancel : (2 : ℝ) ^ l / (S.card : ℝ) ^ 2 *
        (∑ i ∈ range (2 ^ l), (cellCount S n l i : ℝ) * (cellCount S n l (i + q) : ℝ)) *
        (S.card : ℝ) ^ 2 =
        (2 : ℝ) ^ l * ∑ i ∈ range (2 ^ l), (cellCount S n l i : ℝ) * (cellCount S n l (i + q) : ℝ) := by
      field_simp [hSr.ne']
    linarith
  let Pa := (S ×ˢ S).filter fun bc ↦
    a < bc.1 ∧ bc.1 < bc.2 ∧ bc.1 + a < bc.2 + 2 * h ∧ bc.2 + 2 * h < bc.1 + a + 4 * h
  let blk (i : ℕ) := S.filter fun x ↦ (x - 2 ^ n) / h = i
  have hdisj_b : ((range (2 ^ l) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun i ↦ blk i ×ˢ blk (i + q) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro p hp1 hp2
    have e1 := (mem_filter.mp (mem_product.mp hp1).1).2
    have e2 := (mem_filter.mp (mem_product.mp hp2).1).2
    exact hne (e1.symm.trans e2)
  have hsub_P : (range (2 ^ l)).biUnion (fun i ↦ blk i ×ˢ blk (i + q)) ⊆ Pa := by
    intro bc hbc
    obtain ⟨i, _, hmem⟩ := mem_biUnion.mp hbc
    obtain ⟨hb_f, hc_f⟩ := mem_product.mp hmem
    obtain ⟨hbS, hbi⟩ := mem_filter.mp hb_f
    obtain ⟨hcS, hci⟩ := mem_filter.mp hc_f
    have ⟨hb_lo, _⟩ := hS bc.1 hbS
    have ⟨hc_lo, _⟩ := hS bc.2 hcS
    have hdm_b := Nat.div_add_mod (bc.1 - 2 ^ n) h
    have hml_b := Nat.mod_lt (bc.1 - 2 ^ n) hh_pos
    have hdm_c := Nat.div_add_mod (bc.2 - 2 ^ n) h
    have hml_c := Nat.mod_lt (bc.2 - 2 ^ n) hh_pos
    have hdm_a := Nat.div_add_mod a h
    have hml_a := Nat.mod_lt a hh_pos
    rw [hbi, mul_comm h i] at hdm_b
    rw [hci, mul_comm h (i + q), Nat.add_mul] at hdm_c
    change i * h + (bc.1 - 2 ^ n) % h = bc.1 - 2 ^ n at hdm_b
    change i * h + q * h + (bc.2 - 2 ^ n) % h = bc.2 - 2 ^ n at hdm_c
    change h * q + a % h = a at hdm_a
    have hbc1 : bc.1 = 2 ^ n + i * h + (bc.1 - 2 ^ n) % h := by omega
    have hbc2 : bc.2 = 2 ^ n + i * h + q * h + (bc.2 - 2 ^ n) % h := by omega
    have ha_eq : a = q * h + a % h := by linarith only [hdm_a]
    have ha_lt_b : a < bc.1 := by
      calc a < 2 ^ (n - u - 2) := ha_ub
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ bc.1 := hb_lo
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hbS, hcS⟩, ha_lt_b,
      by omega, by omega, by omega⟩
  have hnat_le : ∑ i ∈ range (2 ^ l), cellCount S n l i * cellCount S n l (i + q) ≤ Pa.card := by
    have hc := card_le_card hsub_P
    rw [card_biUnion hdisj_b] at hc
    have heq : ∑ i ∈ range (2 ^ l), (blk i ×ˢ blk (i + q)).card =
        ∑ i ∈ range (2 ^ l), cellCount S n l i * cellCount S n l (i + q) :=
      sum_congr rfl fun i _ ↦ by rw [card_product]; rfl
    rwa [heq] at hc
  exact hpair_ge.trans (by exact_mod_cast hnat_le)

/-- **Uniform upper Banach density zero of well-spaced dyadic scales.**
For any positive integers `b, g, e` (representing `β = 1/b, γ = 1/g, η = 1/e`),
there exists an explicit threshold `T₀` (independent of `A` and `N₀`) such that
for EVERY `B₃` set `A`, every starting exponent `N₀`, and every `T ≥ T₀`, at most
`T / e` exponents in `[N₀, N₀ + T)` are `(b, g)`-good. -/
theorem banach_packing_obstruction (b g e : ℕ) (hb : 1 ≤ b) (hg : 1 ≤ g) (he : 1 ≤ e) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (A : Set ℕ), NtupleCondition A 3 →
      ∀ N₀ T : ℕ, T₀ ≤ T →
        e * ((Ico N₀ (N₀ + T)).filter fun n ↦ GoodShell A b g n).card ≤ T := by
  classical
  let J := 32 * b * g + 1
  have hJ_pos : 1 ≤ J := by omega
  let K := uSeq b e J J
  have hK_pos : 1 ≤ K := by
    have h1 : 0 < uSeq b e J 1 := lt_of_le_of_lt (Nat.zero_le _) (uSeq_pos_succ (b := b) (e := e) (J := J) hb he 0)
    have h2 : uSeq b e J 1 ≤ uSeq b e J J := uSeq_mono b e J (show 1 ≤ J by omega)
    exact lt_of_lt_of_le h1 h2
  refine ⟨10 * e * K + 1, by omega, ?_⟩
  intro A hA N₀ T hT
  have hpow_J : (2 : ℝ) * b * g < (17 / 16 : ℝ) ^ J := by
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) / 16 ≤ (17 / 16 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        push_cast
        have hstep := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 17 / 16)
        have hpow : (17 / 16 : ℝ) ^ (m + 1) = (17 / 16 : ℝ) ^ m * (17 / 16) := by ring
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [hpow]
        nlinarith only [hstep, hm0]
    have h1 := hbern J
    have hJ_r : (J : ℝ) = 32 * (b : ℝ) * g + 1 := by dsimp [J]; push_cast; ring
    linarith
  let G := (Ico N₀ (N₀ + T)).filter fun n ↦ GoodShell A b g n
  have hex_S (n : ℕ) (hn : n ∈ G) :
      ∃ S : Finset ℕ,
        (∀ x ∈ S, x ∈ A ∧ 2 ^ n ≤ x ∧ x < 2 * 2 ^ n) ∧
        2 ^ n ≤ (b * S.card) ^ 3 ∧
        ∀ x ∈ S, ∀ y ∈ S, x < y → (2 ^ n) ^ 2 ≤ (g * (y - x)) ^ 3 :=
    (mem_filter.mp hn).2
  choose! S hS_mem hS_mass hS_sep using hex_S
  have hS_pos (n : ℕ) (hn : n ∈ G) : 0 < (S n).card := by
    by_contra h0
    have hz : (S n).card = 0 := by omega
    have hm := hS_mass n hn
    rw [hz] at hm
    simp at hm
  -- Assign each good n ≥ 3K to some j < J with E(u_{j+1}) ≤ (17/16) E(u_j)
  have hex_j (n : ℕ) (hn : n ∈ G) (h3K : 3 * K ≤ n) :
      ∃ j < J, cellEnergy (S n) n (uSeq b e J (j + 1)) ≤
        (17 / 16 : ℝ) * cellEnergy (S n) n (uSeq b e J j) := by
    by_contra! hall
    have hgrow : ∀ m ≤ J, (17 / 16 : ℝ) ^ m ≤ cellEnergy (S n) n (uSeq b e J m) := by
      intro m hm
      induction m with
      | zero =>
        simp only [pow_zero, uSeq]
        rw [cellEnergy_zero (fun x hx ↦ ⟨(hS_mem n hn x hx).2.1, (hS_mem n hn x hx).2.2⟩) (hS_pos n hn)]
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hall m (by omega)
        have : (17 / 16 : ℝ) ^ (m + 1) = (17 / 16 : ℝ) * (17 / 16 : ℝ) ^ m := by ring
        rw [this]
        nlinarith only [h1, h2]
    have hlow := hgrow J le_rfl
    have hup := cellEnergy_upper_of_good hb hg h3K (hS_mem n hn) (hS_mass n hn) (hS_sep n hn)
    linarith [hlow, hup, hpow_J]
  let assign (n : ℕ) : ℕ :=
    if h : n ∈ G ∧ 3 * K ≤ n then Classical.choose (hex_j n h.1 h.2) else 0
  have hassign_spec (n : ℕ) (hn : n ∈ G) (h3K : 3 * K ≤ n) :
      assign n < J ∧
      cellEnergy (S n) n (uSeq b e J (assign n + 1)) ≤
        (17 / 16 : ℝ) * cellEnergy (S n) n (uSeq b e J (assign n)) := by
    have heq : assign n = Classical.choose (hex_j n hn h3K) := by
      dsimp [assign]
      rw [dite_eq_left ⟨hn, h3K⟩]
    rw [heq]
    exact Classical.choose_spec (hex_j n hn h3K)
  let G_core := G.filter fun n ↦ 3 * K ≤ n ∧ N₀ + K ≤ n
  let badLow := G.filter fun n ↦ n < 3 * K
  let badStart := G.filter fun n ↦ n < N₀ + K
  have hbadLow : badLow.card ≤ 3 * K := by
    calc badLow.card ≤ (range (3 * K)).card :=
          card_le_card fun n hn ↦ mem_range.mpr (mem_filter.mp hn).2
      _ = 3 * K := card_range _
  have hbadStart : badStart.card ≤ K := by
    calc badStart.card ≤ (Ico N₀ (N₀ + K)).card :=
          card_le_card fun n hn ↦ mem_Ico.mpr
            ⟨(mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).1, (mem_filter.mp hn).2⟩
      _ = K := by rw [Nat.card_Ico]; omega
  -- For each j < J, bound those n ∈ G_core assigned to j that lack a tag shell in [n-u-3-R, n-u-3]
  let hasTag (n : ℕ) : Prop :=
    let u := uSeq b e J (assign n)
    let R := Rstep J e u
    ∃ n' ∈ G, n - u - 3 - R ≤ n' ∧ n' ≤ n - u - 3
  let badGap (j : ℕ) :=
    G_core.filter fun n ↦ assign n = j ∧ ¬ hasTag n
  have hbadGap_le (j : ℕ) (hj : j < J) : 8 * J * e * (badGap j).card ≤ T := by
    let u := uSeq b e J j
    let R := Rstep J e u
    have huR_le_K : u + 3 + R ≤ K := by
      have h1 := uSeq_pos_succ (b := b) (e := e) (J := J) hb he j
      have h2 := uSeq_mono b e J (show j + 1 ≤ J by omega)
      change u + R + 5 < uSeq b e J (j + 1) at h1
      change uSeq b e J (j + 1) ≤ K at h2
      omega
    have hR_pos : 0 < R := by dsimp [R, Rstep]; positivity
    let P := G.filter fun p ↦ N₀ + R ≤ p ∧ ∀ t ∈ G, t < p → t + R < p
    have hP_disj : (P : Set ℕ).PairwiseDisjoint fun p ↦ Ico (p - R) p := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, disjoint_left]
      intro z hz₁ hz₂
      have h1 := mem_Ico.mp hz₁
      have h2 := mem_Ico.mp hz₂
      rcases lt_or_gt_of_ne hne with lt | gt
      · have := (mem_filter.mp hp₂).2.2 p₁ (mem_filter.mp hp₁).1 lt; omega
      · have := (mem_filter.mp hp₁).2.2 p₂ (mem_filter.mp hp₂).1 gt; omega
    have hP_sub : P.biUnion (fun p ↦ Ico (p - R) p) ⊆ Ico N₀ (N₀ + T) := by
      intro z hz
      obtain ⟨p, hp, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hpG, hpR, _⟩ := mem_filter.mp hp
      have h1 := mem_Ico.mp hz
      have h2 := mem_Ico.mp (mem_filter.mp hpG).1
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hRP_le_T : R * P.card ≤ T := by
      have h := card_le_card hP_sub
      rw [card_biUnion hP_disj, Nat.card_Ico] at h
      have hsum : ∑ p ∈ P, (Ico (p - R) p).card = R * P.card := by
        calc
          ∑ p ∈ P, (Ico (p - R) p).card = ∑ p ∈ P, R :=
            sum_congr rfl fun p hp ↦ by
              have := (mem_filter.mp hp).2.1
              rw [Nat.card_Ico]; omega
          _ = R * P.card := by simp [mul_comm]
      rw [hsum] at h
      omega
    have hbad_to_P : (badGap j).card ≤ (u + 3) * P.card := by
      let cand (n : ℕ) := G.filter fun p ↦ n < p + u + 3
      have hne_c (n : ℕ) (hn : n ∈ badGap j) : (cand n).Nonempty := by
        have hnG := (mem_filter.mp (mem_filter.mp hn).1).1
        exact ⟨n, mem_filter.mpr ⟨hnG, by omega⟩⟩
      let nextP (n : ℕ) := if h : (cand n).Nonempty then (cand n).min' h else 0
      let f : ℕ → ℕ × ℕ := fun n ↦ (nextP n, n - nextP n)
      have hmaps : Set.MapsTo f (↑(badGap j) : Set ℕ)
          (↑(P ×ˢ range (u + 3)) : Set (ℕ × ℕ)) := by
        intro n hn
        obtain ⟨hn_core, hEq, hntag⟩ := mem_filter.mp (mem_coe.mp hn)
        obtain ⟨hnG, h3K, hNK⟩ := mem_filter.mp hn_core
        have hne := hne_c n (mem_coe.mp hn)
        have hp_eq : nextP n = (cand n).min' hne := dite_eq_left hne
        have hp_mem := min'_mem (cand n) hne
        obtain ⟨hpG, hnp⟩ := mem_filter.mp hp_mem
        have hp_le_n : (cand n).min' hne ≤ n :=
          min'_le (cand n) n (mem_filter.mpr ⟨hnG, by omega⟩)
        have hP_mem : (cand n).min' hne ∈ P := by
          refine mem_filter.mpr ⟨hpG, by omega, ?_⟩
          intro t htG htp
          by_contra hnot
          have htl : t + R ≥ (cand n).min' hne := by omega
          by_cases hgt : n < t + u + 3
          · exact htp.not_ge (min'_le (cand n) t (mem_filter.mpr ⟨htG, hgt⟩))
          · apply hntag
            change ∃ n' ∈ G, n - uSeq b e J (assign n) - 3 - Rstep J e (uSeq b e J (assign n)) ≤ n' ∧
              n' ≤ n - uSeq b e J (assign n) - 3
            rw [hEq]
            exact ⟨t, htG, by change n - u - 3 - R ≤ t; omega, by change t ≤ n - u - 3; omega⟩
        rw [mem_coe, mem_product]
        dsimp [f]
        rw [hp_eq]
        exact ⟨hP_mem, mem_range.mpr (by omega)⟩
      have hinj : Set.InjOn f (↑(badGap j) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        dsimp [f] at h1 h2
        have hne₁ := hne_c n₁ (mem_coe.mp hn₁)
        have hne₂ := hne_c n₂ (mem_coe.mp hn₂)
        have hn₁G := (mem_filter.mp (mem_filter.mp (mem_coe.mp hn₁)).1).1
        have hn₂G := (mem_filter.mp (mem_filter.mp (mem_coe.mp hn₂)).1).1
        have hp₁_le : nextP n₁ ≤ n₁ := by
          rw [show nextP n₁ = (cand n₁).min' hne₁ from dite_eq_left hne₁]
          exact min'_le (cand n₁) n₁ (mem_filter.mpr ⟨hn₁G, by omega⟩)
        have hp₂_le : nextP n₂ ≤ n₂ := by
          rw [show nextP n₂ = (cand n₂).min' hne₂ from dite_eq_left hne₂]
          exact min'_le (cand n₂) n₂ (mem_filter.mpr ⟨hn₂G, by omega⟩)
        omega
      have hc := card_le_card_of_injOn f hmaps hinj
      simpa [card_product, mul_comm] using hc
    calc
      8 * J * e * (badGap j).card ≤ 8 * J * e * ((u + 3) * P.card) :=
        Nat.mul_le_mul_left _ hbad_to_P
      _ = R * P.card := by dsimp [R, Rstep]; ring
      _ ≤ T := hRP_le_T
  let retained := G_core.filter hasTag
  have hG_cover : G.card ≤ badLow.card + badStart.card +
      (∑ j ∈ range J, (badGap j).card) + retained.card := by
    have hsub : G ⊆ badLow ∪ badStart ∪ ((range J).biUnion badGap) ∪ retained := by
      intro n hn
      by_cases h1 : n < 3 * K
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, h1⟩)))
      by_cases h2 : n < N₀ + K
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn, h2⟩)))
      have hn_core : n ∈ G_core := mem_filter.mpr ⟨hn, by omega, by omega⟩
      by_cases h3 : hasTag n
      · exact mem_union_right _ (mem_filter.mpr ⟨hn_core, h3⟩)
      · have hj := (hassign_spec n hn (by omega)).1
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨assign n, mem_range.mpr hj, mem_filter.mpr ⟨hn_core, rfl, h3⟩⟩))
    calc
      G.card ≤ (badLow ∪ badStart ∪ ((range J).biUnion badGap) ∪ retained).card := card_le_card hsub
      _ ≤ (badLow ∪ badStart ∪ ((range J).biUnion badGap)).card + retained.card := card_union_le ..
      _ ≤ ((badLow ∪ badStart).card + ((range J).biUnion badGap).card) + retained.card :=
          Nat.add_le_add_right (card_union_le ..) _
      _ ≤ (badLow.card + badStart.card + (∑ j ∈ range J, (badGap j).card)) + retained.card :=
          Nat.add_le_add_right (Nat.add_le_add (card_union_le ..) card_biUnion_le) _
  -- Triple counting on retained shells
  let tagOf (n : ℕ) : ℕ :=
    if h : hasTag n then Classical.choose h else 0
  have htag_spec (n : ℕ) (ht : hasTag n) :
      tagOf n ∈ G ∧
      n - uSeq b e J (assign n) - 3 - Rstep J e (uSeq b e J (assign n)) ≤ tagOf n ∧
      tagOf n ≤ n - uSeq b e J (assign n) - 3 := by
    simpa [tagOf, dite_eq_left ht] using Classical.choose_spec ht
  let levelSet (n : ℕ) : Finset ℕ :=
    let j := assign n
    let u := uSeq b e J j
    let R := Rstep J e u
    Ioc (u + R + 5) (uSeq b e J (j + 1))
  let triplesAt (n l : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    let h := 2 ^ (n - l)
    ((S (tagOf n)) ×ˢ ((S n) ×ˢ (S n))).filter fun t ↦
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.2.1 + t.1 < t.2.2 + 2 * h ∧
      t.2.2 + 2 * h < t.2.1 + t.1 + 4 * h
  -- Global injection for each fixed m = n - l
  let Mset := Ico (N₀ - K) (N₀ + T)
  have hM_card : Mset.card ≤ T + K := by dsimp [Mset]; rw [Nat.card_Ico]; omega
  let rows := retained.biUnion fun n ↦ (levelSet n).image fun l ↦ (n, l)
  have hglobal (m : ℕ) (hm : m ∈ Mset) :
      ∑ p ∈ rows.filter (fun p ↦ p.1 - p.2 = m), (triplesAt p.1 p.2).card ≤ 4 * 2 ^ m := by
    let Rm := rows.filter fun p ↦ p.1 - p.2 = m
    let All := Rm.sigma fun p ↦ triplesAt p.1 p.2
    have hsum_eq : ∑ p ∈ Rm, (triplesAt p.1 p.2).card = All.card := (card_sigma ..).symm
    rw [hsum_eq, ← card_range (4 * 2 ^ m)]
    let f : (Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) → ℕ := fun q ↦ q.2.2.2 + 2 * 2 ^ m - (q.2.2.1 + q.2.1)
    have hinfo (q : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) (hq : q ∈ All) :
        q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧
        q.2.1 < 2 ^ q.1.1 ∧ 2 ^ q.1.1 ≤ q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < 2 * 2 ^ q.1.1 ∧
        q.2.2.1 + q.2.1 < q.2.2.2 + 2 * 2 ^ m ∧
        q.2.2.2 + 2 * 2 ^ m < q.2.2.1 + q.2.1 + 4 * 2 ^ m := by
      obtain ⟨hpR, ht⟩ := mem_sigma.mp hq
      obtain ⟨hpRow, hpm⟩ := mem_filter.mp hpR
      obtain ⟨n, hnRet, hpImg⟩ := mem_biUnion.mp hpRow
      obtain ⟨l, _, hpl⟩ := mem_image.mp hpImg
      obtain ⟨hnCore, htag⟩ := mem_filter.mp hnRet
      obtain ⟨hnG, _, _⟩ := mem_filter.mp hnCore
      obtain ⟨hn'G, _, hn'hi⟩ := htag_spec n htag
      have hq1 : q.1 = (n, l) := hpl.symm
      rw [hq1] at ht hpm ⊢
      obtain ⟨ht_prod, _, hlt2, hb1, hb2⟩ := mem_filter.mp ht
      obtain ⟨ha, hbc⟩ := mem_product.mp ht_prod
      obtain ⟨hb', hc'⟩ := mem_product.mp hbc
      have ⟨haA, _, ha_hi⟩ := hS_mem (tagOf n) hn'G q.2.1 ha
      have ⟨hbA, hb_lo, _⟩ := hS_mem n hnG q.2.2.1 hb'
      have ⟨hcA, _, hc_hi⟩ := hS_mem n hnG q.2.2.2 hc'
      have ha_lt : q.2.1 < 2 ^ n := by
        calc
          q.2.1 < 2 * 2 ^ (tagOf n) := ha_hi
          _ = 2 ^ (tagOf n + 1) := by ring
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp at hpm ⊢
      rw [hpm] at hb1 hb2
      exact ⟨haA, hbA, hcA, ha_lt, hb_lo, hlt2, hc_hi, hb1, hb2⟩
    have hmaps : Set.MapsTo f (↑All : Set (Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ)) (↑(range (4 * 2 ^ m)) : Set ℕ) := by
      intro q hq
      have h := hinfo q (mem_coe.mp hq)
      rw [mem_coe, mem_range]
      dsimp [f]
      omega
    have hinj : Set.InjOn f (↑All : Set (Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ)) := by
      rintro ⟨⟨n₁, l₁⟩, a₁, b₁, c₁⟩ hq₁ ⟨⟨n₂, l₂⟩, a₂, b₂, c₂⟩ hq₂ he
      have h₁ := hinfo _ (mem_coe.mp hq₁)
      have h₂ := hinfo _ (mem_coe.mp hq₂)
      have hp₁ := mem_filter.mp (mem_sigma.mp (mem_coe.mp hq₁)).1
      have hp₂ := mem_filter.mp (mem_sigma.mp (mem_coe.mp hq₂)).1
      have hsub1 : n₁ - l₁ = m := hp₁.2
      have hsub2 : n₂ - l₂ = m := hp₂.2
      obtain ⟨n₁', hn₁Ret, hImg₁⟩ := mem_biUnion.mp hp₁.1
      obtain ⟨l₁', hl₁L, he₁⟩ := mem_image.mp hImg₁
      have hn₁_eq : n₁' = n₁ := congrArg Prod.fst he₁
      have hl₁_eq : l₁' = l₁ := congrArg Prod.snd he₁
      subst n₁' l₁'
      obtain ⟨n₂', hn₂Ret, hImg₂⟩ := mem_biUnion.mp hp₂.1
      obtain ⟨l₂', hl₂L, he₂⟩ := mem_image.mp hImg₂
      have hn₂_eq : n₂' = n₂ := congrArg Prod.fst he₂
      have hl₂_eq : l₂' = l₂ := congrArg Prod.snd he₂
      subst n₂' l₂'
      have hl₁_le : l₁ ≤ n₁ := by
        have h1 := (mem_Ioc.mp hl₁L).2
        have h2 := (hassign_spec n₁ (mem_filter.mp (mem_filter.mp hn₁Ret).1).1
          (mem_filter.mp (mem_filter.mp hn₁Ret).1).2.1).1
        have h3 := uSeq_mono b e J (show assign n₁ + 1 ≤ J by omega)
        have h4 := (mem_filter.mp (mem_filter.mp hn₁Ret).1).2.1
        omega
      have hl₂_le : l₂ ≤ n₂ := by
        have h1 := (mem_Ioc.mp hl₂L).2
        have h2 := (hassign_spec n₂ (mem_filter.mp (mem_filter.mp hn₂Ret).1).1
          (mem_filter.mp (mem_filter.mp hn₂Ret).1).2.1).1
        have h3 := uSeq_mono b e J (show assign n₂ + 1 ≤ J by omega)
        have h4 := (mem_filter.mp (mem_filter.mp hn₂Ret).1).2.1
        omega
      have hsub1' : n₁ - l₁ = m := hsub1
      have hsub2' : n₂ - l₂ = m := hsub2
      dsimp only [Prod.fst, Prod.snd] at h₁ h₂
      have hsum : c₁ + b₂ + a₂ = c₂ + b₁ + a₁ := by dsimp [f] at he; omega
      have hms : ({c₁, b₂, a₂} : Multiset ℕ) = {c₂, b₁, a₁} := by
        apply hA
        · simpa using And.intro h₁.2.2.1 (And.intro h₂.2.1 h₂.1)
        · simpa using And.intro h₂.2.2.1 (And.intro h₁.2.1 h₁.1)
        · simp
        · simp
        · simpa [add_assoc] using hsum
      have hn_eq : n₁ = n₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with lt | gt
        · have hbound : 2 * 2 ^ n₁ ≤ 2 ^ n₂ := by
            calc 2 * 2 ^ n₁ = 2 ^ (n₁ + 1) := by ring
              _ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by decide) (by omega)
          have hmem : c₂ ∈ ({c₁, b₂, a₂} : Multiset ℕ) :=
            hms.symm ▸ (by simp : c₂ ∈ ({c₂, b₁, a₁} : Multiset ℕ))
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          omega
        · have hbound : 2 * 2 ^ n₂ ≤ 2 ^ n₁ := by
            calc 2 * 2 ^ n₂ = 2 ^ (n₂ + 1) := by ring
              _ ≤ 2 ^ n₁ := Nat.pow_le_pow_right (by decide) (by omega)
          have hmem : c₁ ∈ ({c₂, b₁, a₁} : Multiset ℕ) :=
            hms ▸ (by simp : c₁ ∈ ({c₁, b₂, a₂} : Multiset ℕ))
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          omega
      subst n₂
      have hl_eq : l₁ = l₂ := by omega
      subst l₂
      have hmem : c₁ ∈ ({c₂, b₁, a₁} : Multiset ℕ) :=
        hms ▸ (by simp : c₁ ∈ ({c₁, b₂, a₂} : Multiset ℕ))
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      have hc_eq : c₁ = c₂ := by omega
      subst c₂
      have hpair : ({b₂, a₂} : Multiset ℕ) = {b₁, a₁} := (Multiset.cons_inj_right c₁).mp hms
      have ha_mem : a₁ ∈ ({b₂, a₂} : Multiset ℕ) :=
        hpair.symm ▸ (by simp : a₁ ∈ ({b₁, a₁} : Multiset ℕ))
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
      have ha_eq : a₁ = a₂ := by omega
      have hb_eq : b₁ = b₂ := by omega
      subst a₂ b₂
      rfl
    exact card_le_card_of_injOn f hmaps hinj
  -- Lower bound per retained shell
  have hshell_lb (n : ℕ) (hnRet : n ∈ retained) :
      (96 / 5 : ℝ) * e ≤ ∑ l ∈ levelSet n, ((triplesAt n l).card : ℝ) / (2 : ℝ) ^ (n - l) := by
    obtain ⟨hnCore, htag⟩ := mem_filter.mp hnRet
    obtain ⟨hnG, h3K, _⟩ := mem_filter.mp hnCore
    obtain ⟨hj_lt, hflat⟩ := hassign_spec n hnG h3K
    obtain ⟨hn'G, hn'lo, hn'hi⟩ := htag_spec n htag
    let j := assign n
    let u := uSeq b e J j
    let R := Rstep J e u
    let L := Lstep b e u R
    have hL_card : (levelSet n).card = L := by
      dsimp [levelSet, u, R, L, j]
      rw [Nat.card_Ioc]
      dsimp [uSeq, Lstep]
      omega
    have hper_l (l : ℕ) (hl : l ∈ levelSet n) :
        (1 : ℝ) / (5 * (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3) ≤
        ((triplesAt n l).card : ℝ) / (2 : ℝ) ^ (n - l) := by
      obtain ⟨hl_lo, hl_hi⟩ := mem_Ioc.mp hl
      have hl_lo' : u + R + 5 < l := hl_lo
      have hl_hi' : l ≤ uSeq b e J (j + 1) := hl_hi
      have huR_le_K : uSeq b e J (j + 1) ≤ K := uSeq_mono b e J (by omega)
      have hl_le_n : l ≤ n := by omega
      have hll : l ≤ uSeq b e J (j + 1) := hl_hi'
      have hul : u ≤ l := by omega
      have hlu : u + 2 ≤ l := by omega
      have h3uR : u + 3 + R ≤ K := by
        have := uSeq_pos_succ (b := b) (e := e) (J := J) hb he j
        change u + R + 5 < uSeq b e J (j + 1) at this
        omega
      let h := 2 ^ (n - l)
      have hmul_nh : 2 ^ l * h = 2 ^ n := by dsimp [h]; rw [← pow_add]; congr 1; omega
      have hper_a (a : ℕ) (ha : a ∈ S (tagOf n)) :
          (1 / 5 : ℝ) * ((S n).card : ℝ) ^ 2 / (2 : ℝ) ^ l ≤
          (((((S n) ×ˢ (S n)).filter fun bc ↦
            a < bc.1 ∧ bc.1 < bc.2 ∧
            bc.1 + a < bc.2 + 2 * h ∧
            bc.2 + 2 * h < bc.1 + a + 4 * h).card : ℕ) : ℝ) := by
        obtain ⟨_, ha_lo, ha_hi⟩ := hS_mem (tagOf n) hn'G a ha
        have htag_hi : tagOf n + 1 ≤ n - u - 2 := by change tagOf n ≤ n - u - 3 at hn'hi; omega
        have htag_lo : n - u - 3 - R ≤ tagOf n := hn'lo
        have ha_ub : a < 2 ^ (n - u - 2) := by
          calc a < 2 * 2 ^ (tagOf n) := ha_hi
            _ = 2 ^ (tagOf n + 1) := by ring
            _ ≤ 2 ^ (n - u - 2) := Nat.pow_le_pow_right (by decide) htag_hi
        have ha_lb : 2 ^ (n - u - 3 - R) ≤ a :=
          (Nat.pow_le_pow_right (by decide) htag_lo).trans ha_lo
        have h2h_lt_a : 2 * h < a := by
          calc 2 * h = 2 ^ (n - l + 1) := by dsimp [h]; ring
            _ < 2 ^ (n - u - 3 - R) := Nat.pow_lt_pow_right (by decide) (by omega)
            _ ≤ a := ha_lb
        exact cellCount_shift_pairs (fun x hx ↦ ⟨(hS_mem n hnG x hx).2.1, (hS_mem n hnG x hx).2.2⟩)
          (hS_pos n hnG) hul hll (by omega) hflat ha_ub h2h_lt_a hlu hl_le_n
      -- Sum over a ∈ S (tagOf n)
      have htri_eq : (triplesAt n l).card =
          ∑ a ∈ S (tagOf n), (((S n) ×ˢ (S n)).filter fun bc ↦
            a < bc.1 ∧ bc.1 < bc.2 ∧
            bc.1 + a < bc.2 + 2 * h ∧ bc.2 + 2 * h < bc.1 + a + 4 * h).card := by
        let T := triplesAt n l
        rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := S (tagOf n))
          (fun t ht ↦ (mem_product.mp (mem_filter.mp ht).1).1)]
        refine sum_congr rfl fun a ha ↦ ?_
        let Pa := (S n ×ˢ S n).filter fun bc ↦
          a < bc.1 ∧ bc.1 < bc.2 ∧
          bc.1 + a < bc.2 + 2 * h ∧ bc.2 + 2 * h < bc.1 + a + 4 * h
        have heq_f : T.filter (fun t ↦ t.1 = a) = Pa.image (fun bc ↦ (a, bc)) := by
          ext ⟨a', b', c'⟩
          simp only [T, Pa, triplesAt, mem_filter, mem_product, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨_, hb', hc'⟩, hrest⟩, rfl⟩
            exact ⟨(b', c'), ⟨⟨hb', hc'⟩, hrest⟩, rfl, rfl⟩
          · rintro ⟨⟨b'', c''⟩, ⟨⟨hb', hc'⟩, hrest⟩, rfl, hpair⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            exact ⟨⟨⟨ha, hb', hc'⟩, hrest⟩, rfl⟩
        rw [heq_f, card_image_of_injective _ (fun _ _ he ↦ congrArg Prod.snd he)]
      have htri_sum : (S (tagOf n)).card * ((1 / 5 : ℝ) * ((S n).card : ℝ) ^ 2 / (2 : ℝ) ^ l) ≤
          ((triplesAt n l).card : ℝ) := by
        rw [htri_eq, Nat.cast_sum]
        calc
          ((S (tagOf n)).card : ℝ) * ((1 / 5 : ℝ) * ((S n).card : ℝ) ^ 2 / (2 : ℝ) ^ l)
              = ∑ _ ∈ S (tagOf n), ((1 / 5 : ℝ) * ((S n).card : ℝ) ^ 2 / (2 : ℝ) ^ l) := by simp
          _ ≤ _ := sum_le_sum hper_a
      -- Use mass lower bounds on S (tagOf n) and S n
      have hprod_lb : 2 ^ n ≤ 2 ^ (u + 3 + R) * b ^ 3 * ((S (tagOf n)).card * (S n).card ^ 2) := by
        apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
        have h1 : 2 ^ n ≤ 2 ^ (u + 3 + R) * (b * (S (tagOf n)).card) ^ 3 := by
          have hexp : n ≤ u + 3 + R + tagOf n := by
            have hlo : n - u - 3 - R ≤ tagOf n := hn'lo
            omega
          calc 2 ^ n ≤ 2 ^ (u + 3 + R) * 2 ^ (tagOf n) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp
            _ ≤ 2 ^ (u + 3 + R) * (b * (S (tagOf n)).card) ^ 3 :=
                Nat.mul_le_mul_left _ (hS_mass (tagOf n) hn'G)
        have h2 : (2 ^ n) ^ 2 ≤ ((b * (S n).card) ^ 3) ^ 2 := Nat.pow_le_pow_left (hS_mass n hnG) 2
        have h3 : 2 ^ (u + 3 + R) ≤ (2 ^ (u + 3 + R)) ^ 3 :=
          Nat.le_self_pow (by decide : 3 ≠ 0) _
        calc
          (2 ^ n) ^ 3 = 2 ^ n * (2 ^ n) ^ 2 := by ring
          _ ≤ (2 ^ (u + 3 + R) * (b * (S (tagOf n)).card) ^ 3) * ((b * (S n).card) ^ 3) ^ 2 :=
              Nat.mul_le_mul h1 h2
          _ ≤ (2 ^ (u + 3 + R)) ^ 3 * (b * (S (tagOf n)).card) ^ 3 * ((b * (S n).card) ^ 3) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
          _ = (2 ^ (u + 3 + R) * b ^ 3 * ((S (tagOf n)).card * (S n).card ^ 2)) ^ 3 := by ring
      have hprod_r : (2 : ℝ) ^ n ≤
          (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3 * ((S (tagOf n)).card * ((S n).card : ℝ) ^ 2) := by
        exact_mod_cast hprod_lb
      have h2n_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ l * (2 : ℝ) ^ (n - l) := by
        exact_mod_cast hmul_nh.symm
      have hden_pos : (0 : ℝ) < 5 * (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3 * (2 : ℝ) ^ l := by
        positivity
      have hdiv_ge : (1 : ℝ) / (5 * (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3) ≤
          ((S (tagOf n)).card : ℝ) * ((1 / 5 : ℝ) * ((S n).card : ℝ) ^ 2 / (2 : ℝ) ^ l) /
          (2 : ℝ) ^ (n - l) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [h2n_eq] at hprod_r
        have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
        have : ((S (tagOf n)).card : ℝ) * ((1 / 5 : ℝ) * ((S n).card : ℝ) ^ 2 / (2 : ℝ) ^ l) *
            (5 * (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3) =
            (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3 *
              ((S (tagOf n)).card * ((S n).card : ℝ) ^ 2) / (2 : ℝ) ^ l := by ring
        have hstep := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ l)).mpr hprod_r
        have hcancel : (2 : ℝ) ^ l * (2 : ℝ) ^ (n - l) / (2 : ℝ) ^ l = (2 : ℝ) ^ (n - l) := by
          field_simp [h2l]
        linarith
      exact hdiv_ge.trans (div_le_div_of_nonneg_right htri_sum (by positivity))
    calc
      (96 / 5 : ℝ) * e
          = (L : ℝ) * ((1 : ℝ) / (5 * (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3)) := by
            have h1 : (2 : ℝ) ^ (u + 3 + R) ≠ 0 := by positivity
            have h2 : (b : ℝ) ≠ 0 := by positivity
            dsimp [L, Lstep]
            push_cast
            field_simp [h1, h2]
      _ = ∑ _ ∈ levelSet n, ((1 : ℝ) / (5 * (2 : ℝ) ^ (u + 3 + R) * (b : ℝ) ^ 3)) := by
            rw [sum_const, nsmul_eq_mul, hL_card]
      _ ≤ _ := sum_le_sum hper_l
  -- Double count ∑_{p ∈ rows} triplesAt(p) / 2^(p.1 - p.2)
  have hrows_sub : ∀ p ∈ rows, p.1 - p.2 ∈ Mset := by
    intro p hp
    obtain ⟨n, hnRet, hpImg⟩ := mem_biUnion.mp hp
    obtain ⟨l, hlLev, rfl⟩ := mem_image.mp hpImg
    obtain ⟨hnCore, _⟩ := mem_filter.mp hnRet
    obtain ⟨hnG, h3K, _⟩ := mem_filter.mp hnCore
    have hn_in := mem_Ico.mp (mem_filter.mp hnG).1
    have hj_lt := (hassign_spec n hnG h3K).1
    have hl_le : l ≤ K := (mem_Ioc.mp hlLev).2.trans (uSeq_mono b e J (by omega))
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hdouble_lb : (96 / 5 : ℝ) * e * (retained.card : ℝ) ≤
      ∑ p ∈ rows, ((triplesAt p.1 p.2).card : ℝ) / (2 : ℝ) ^ (p.1 - p.2) := by
    rw [show rows = retained.biUnion (fun n ↦ (levelSet n).image fun l ↦ (n, l)) from rfl]
    rw [sum_biUnion]
    · calc
        (96 / 5 : ℝ) * e * (retained.card : ℝ)
            = ∑ _ ∈ retained, ((96 / 5 : ℝ) * e) := by simp [mul_comm]
        _ ≤ ∑ n ∈ retained, ∑ l ∈ levelSet n,
              ((triplesAt n l).card : ℝ) / (2 : ℝ) ^ (n - l) := sum_le_sum hshell_lb
        _ = _ := by
            refine sum_congr rfl fun n _ ↦ ?_
            rw [sum_image (by intro l₁ _ l₂ _ he; exact congrArg Prod.snd he)]
    · intro n₁ _ n₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp1 hp2
      obtain ⟨l₁, _, he1⟩ := mem_image.mp hp1
      obtain ⟨l₂, _, he2⟩ := mem_image.mp hp2
      exact hne ((congrArg Prod.fst he1).trans (congrArg Prod.fst he2).symm)
  have hdouble_ub : ∑ p ∈ rows, ((triplesAt p.1 p.2).card : ℝ) / (2 : ℝ) ^ (p.1 - p.2) ≤
      4 * ((T : ℝ) + K) := by
    rw [← sum_fiberwise_of_maps_to hrows_sub]
    calc
      ∑ m ∈ Mset, ∑ p ∈ rows.filter (fun p ↦ p.1 - p.2 = m),
          ((triplesAt p.1 p.2).card : ℝ) / (2 : ℝ) ^ (p.1 - p.2)
          = ∑ m ∈ Mset, (∑ p ∈ rows.filter (fun p ↦ p.1 - p.2 = m),
              ((triplesAt p.1 p.2).card : ℝ)) / (2 : ℝ) ^ m := by
            refine sum_congr rfl fun m _ ↦ ?_
            simp_rw [div_eq_mul_inv]
            rw [sum_mul]
            refine sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
      _ ≤ ∑ _ ∈ Mset, (4 : ℝ) := by
            refine sum_le_sum fun m hm ↦ ?_
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
            exact_mod_cast hglobal m hm
      _ = 4 * (Mset.card : ℝ) := by simp [mul_comm]
      _ ≤ 4 * ((T : ℝ) + K) := by
            have : (Mset.card : ℝ) ≤ (T : ℝ) + K := by exact_mod_cast hM_card
            linarith
  have hret_r : 24 * (e : ℝ) * (retained.card : ℝ) ≤ 5 * ((T : ℝ) + K) := by
    linarith [hdouble_lb, hdouble_ub]
  have hgap_sum_r : 8 * (e : ℝ) * ∑ j ∈ range J, ((badGap j).card : ℝ) ≤ (T : ℝ) := by
    have hnat : 8 * J * e * ∑ j ∈ range J, (badGap j).card ≤ J * T := by
      rw [mul_sum]
      calc
        ∑ j ∈ range J, 8 * J * e * (badGap j).card ≤ ∑ _ ∈ range J, T :=
          sum_le_sum fun j hj ↦ hbadGap_le j (mem_range.mp hj)
        _ = J * T := by simp
    have hnat' : 8 * e * ∑ j ∈ range J, (badGap j).card ≤ T := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < J by omega)
      linarith only [hnat]
    exact_mod_cast hnat'
  have hcover_r : (G.card : ℝ) ≤ (badLow.card : ℝ) + (badStart.card : ℝ) +
      (∑ j ∈ range J, ((badGap j).card : ℝ)) + (retained.card : ℝ) := by
    exact_mod_cast hG_cover
  have hbl_r : (badLow.card : ℝ) ≤ 3 * K := by exact_mod_cast hbadLow
  have hbs_r : (badStart.card : ℝ) ≤ K := by exact_mod_cast hbadStart
  have hT_r : 10 * (e : ℝ) * K ≤ (T : ℝ) := by
    have : 10 * e * K ≤ T := by omega
    exact_mod_cast this
  have he_r : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hK_r : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
  have hfinal_r : (e : ℝ) * (G.card : ℝ) ≤ (T : ℝ) := by
    nlinarith only [hcover_r, hbl_r, hbs_r, hgap_sum_r, hret_r, hT_r, he_r, hK_r]
  exact_mod_cast hfinal_r

#print axioms banach_packing_obstruction
end Erdos41
