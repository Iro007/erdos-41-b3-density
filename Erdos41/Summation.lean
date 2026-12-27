module

public import Erdos41.Location

/-! Geometric summation over the layers for a fixed integer target. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

def gap (p n : ℕ) := p-n + (n-p)
def tail (p n : ℕ) : ℝ := (3/4:ℝ)^(gap p n)

theorem tail_pos (p n : ℕ) : 0 < tail p n := by unfold tail; positivity

theorem tail_sum (p M : ℕ) : ∑ i ∈ range M, tail p i ≤ 8 := by
  let A := (range M).filter (· ≤ p)
  let B := (range M).filter (¬ · ≤ p)
  let g := fun j : ℕ ↦ (3/4:ℝ)^j
  have part (S : Finset ℕ) (hi : Set.InjOn (gap p) (S : Set ℕ))
      (hs : S ⊆ range M) : ∑ i ∈ S, tail p i ≤ 4 := by
    have hsub : S.image (gap p) ⊆ range (p+M+1) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have := mem_range.mp (hs hi)
      rw [mem_range, gap]
      omega
    change ∑ i ∈ S, g (gap p i) ≤ _
    rw [← sum_image hi]
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ ↦ by unfold g; positivity)).trans ?_
    exact geometric _ _ (by norm_num) (by norm_num) (by norm_num) _
  have ha : Set.InjOn (gap p) (A : Set ℕ) := by
    intro i hi j hj h
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold gap at h
    omega
  have hb : Set.InjOn (gap p) (B : Set ℕ) := by
    intro i hi j hj h
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold gap at h
    omega
  rw [← sum_filter_add_sum_filter_not _ (· ≤ p)]
  exact (add_le_add (part A ha (filter_subset ..)) (part B hb (filter_subset ..))).trans
    (by norm_num)

theorem rate_tail {p n m k : ℕ} (h₁ : m ≤ n) (h₂ : k ≤ m) (hk : k ≤ p) (hn : p ≤ n) :
    rate n m k ≤ tail p n * tail p m * tail p k := by
  let d := n+m-(k+k)
  have he : rate n m k = (1/2:ℝ)^d := by
    rw [rate, ← pow_add, mul_assoc, ← pow_add,
      show n+m = d+(k+k) by unfold d; omega, pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [he, tail, tail, tail, ← pow_add, ← pow_add]
  calc
    _ ≤ ((3/4:ℝ)^2)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    _ ≤ _ := by
      rw [← pow_mul]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      unfold d gap
      omega

def Good (p : ℕ) (t : ℤ) (a b c : Bool) (n m k : ℕ) : Prop :=
  |(orient a (layer n) * orient b (layer m) * orient c (layer k)).coeff t| ≤
    (8*C) * tail p n * tail p m * tail p k

variable {p n m k : ℕ} {t : ℤ} {a b c : Bool}

theorem Good.sorted (hp : Pivot p t.natAbs) (h₁ : m ≤ n) (h₂ : k ≤ m) : Good p t a b c n m k := by
  unfold Good
  by_cases h : (orient a (layer n) * orient b (layer m) * orient c (layer k)).coeff t = 0
  · rw [h, abs_zero]
    have := C_pos
    unfold tail
    positivity
  have he := layer_location h₁ h₂ h
  rw [mul_assoc (8*C) _ _, mul_assoc (8*C) _ _]
  exact (triple_layer ..).trans (mul_le_mul_of_nonneg_left
    (rate_tail h₁ h₂ (hp.1 _ he.1) (hp.2 _ he.2)) (by have := C_pos; positivity))

theorem Good.swap (h : Good p t b a c m n k) : Good p t a b c n m k := by
  unfold Good at *
  rwa [mul_comm (orient a _) (orient b _), mul_right_comm (8*C) (tail p n) (tail p m)]

theorem Good.flip (h : Good p t a c b n k m) : Good p t a b c n m k := by
  unfold Good at *
  rwa [mul_right_comm (orient a _) (orient b _) (orient c _),
    mul_right_comm _ (tail p m) (tail p k)]

theorem good (hp : Pivot p t.natAbs) (a b c : Bool) (n m k : ℕ) : Good p t a b c n m k := by
  rcases le_total m n with h | h
  · rcases le_total k m with h' | h'
    · exact Good.sorted hp h h'
    · rcases le_total k n with h'' | h''
      · exact (Good.sorted hp h'' h').flip
      · exact (Good.sorted hp h'' h).swap.flip
  · rcases le_total k n with h' | h'
    · exact (Good.sorted hp h h').swap
    · rcases le_total k m with h'' | h''
      · exact (Good.sorted hp h'' h').flip.swap
      · exact (Good.sorted hp h'' h).swap.flip.swap

def partialWeight (M : ℕ) := ∑ n ∈ range M, layer n

theorem signed_bound (M : ℕ) (t : ℤ) (a b c : Bool) :
    |(orient a (partialWeight M) * orient b (partialWeight M) *
      orient c (partialWeight M)).coeff t| ≤ 4096*C := by
  obtain ⟨p, hp⟩ := pivot_exists t.natAbs
  unfold partialWeight
  rw [orient_sum, orient_sum, orient_sum]
  refine (sum_coeff_bound _ _ _ _ _ _ (tail p) (tail p) (tail p) (8*C) t
    (fun i _ j _ k _ ↦ good hp _ _ _ i j k)).trans ?_
  have := C_pos
  have hn : 0 ≤ ∑ i ∈ range M, tail p i := sum_nonneg fun _ _ ↦ (tail_pos ..).le
  refine le_trans (b := 8*C * 8 * 8 * 8) ?_ (le_of_eq (by ring))
  gcongr <;> apply tail_sum

#print axioms signed_bound
end Erdos41
