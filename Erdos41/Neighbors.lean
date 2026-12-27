module

public import Erdos41.Seeds

/-! The graph on possible additional entries joins two vertices if their
translates overlap. A large pool has many vertices of large degree. -/

@[expose] public section
namespace Erdos41
open Finset

variable {T U V : Finset ℕ} {r X q : ℕ}

/-- Count pairs of translates meeting at each point of the ambient interval. -/
private theorem count_intersections (h : Seeds T U r X) (hV : V ⊆ range X) :
    (V.card * r^2)^2 ≤ 3*X * (∑ v ∈ V, ∑ w ∈ V,
      (translates T U v ∩ translates T U w).card) := by
  let W := range (3*X)
  let f (x v : ℕ) : ℕ := if x ∈ translates T U v then 1 else 0
  let g (x : ℕ) := ∑ v ∈ V, f x v
  have sum_g : ∑ x ∈ W, g x = V.card * r^2 := by
    unfold g
    rw [sum_comm]
    refine sum_const_nat fun v hv ↦ ?_
    have he : W.filter (· ∈ translates T U v) = translates T U v := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun hx ↦ h.small_shift (hV hv) hx)
    unfold f
    rw [sum_boole, Nat.cast_id, he, h.card]
  have sq_g : ∑ x ∈ W, g x ^ 2 =
      ∑ v ∈ V, ∑ w ∈ V, (translates T U v ∩ translates T U w).card := by
    simp only [g, pow_two, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v hv ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    have he : W.filter (· ∈ translates T U v ∩ translates T U w) =
        translates T U v ∩ translates T U w := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun hx ↦
        h.small_shift (hV hv) (mem_inter.mp hx).1)
    calc
      _ = ∑ x ∈ W, if x ∈ translates T U v ∩ translates T U w then 1 else 0 := by
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases a : x ∈ translates T U v <;> simp [f, a]
      _ = _ := by rw [sum_boole, he, Nat.cast_id]
  have cs := sum_mul_sq_le_sq_mul_sq W (fun _ ↦ 1) g
  simpa only [one_mul, one_pow, sum_g, sq_g, sum_const, smul_eq_mul, mul_one,
    W, card_range] using cs

/-- Include a loop at every vertex, for use when deleting a neighborhood. -/
def nbr (T U V : Finset ℕ) (v : ℕ) : Finset ℕ :=
  V.filter fun w ↦ ¬ Disjoint (translates T U v) (translates T U w)

private theorem degree_bound (h : Seeds T U r X) (hr : 0 < r) (hV : V ⊆ range X)
    (hsize : 6*X ≤ V.card*r^2) :
    V.card^2 * r^3 ≤ 12*X * ∑ v ∈ V, (nbr T U V v).card := by
  have row (v : ℕ) (hv : v ∈ V) :
      ∑ w ∈ V, (translates T U v ∩ translates T U w).card ≤
      r^2 + 2*r*(nbr T U V v).card := by
    calc
      _ ≤ ∑ w ∈ V, ((if v = w then r^2 else 0) +
            2*r * (if ¬ Disjoint (translates T U v) (translates T U w) then 1 else 0)) := by
        refine sum_le_sum fun w _ ↦ ?_
        by_cases he : v = w
        · subst w
          simp [h.card]
        rw [ite_eq_right he, zero_add]
        split
        · simpa using h.overlap he
        · rename_i hn
          simp [disjoint_iff_inter_eq_empty.mp (not_not.mp hn)]
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left hv, ← mul_sum, sum_boole, Nat.cast_id]
        rfl
  have total := sum_le_sum row
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at total
  have h1 := (count_intersections h hV).trans (Nat.mul_le_mul_left _ total)
  apply Nat.le_of_mul_le_mul_right _ hr
  linarith only [h1, Nat.mul_le_mul_right (V.card*r^2) hsize]

def hot (T U V : Finset ℕ) (q : ℕ) : Finset ℕ :=
  V.filter fun v ↦ V.card ≤ q * (nbr T U V v).card

theorem Seeds.many_hot (h : Seeds T U r X) (hr : 0 < r) (hV : V ⊆ range X)
    (hsize : 6*X ≤ V.card*r^2) (hq : 24*X ≤ q*r^3) :
    V.card ≤ q * (hot T U V q).card := by
  by_cases he : V.card = 0
  · simp [he]
  have hs : 2*V.card^2 ≤ q * ∑ v ∈ V, (nbr T U V v).card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hr 3)
    linarith only [degree_bound h hr hV hsize,
      Nat.mul_le_mul_right (∑ v ∈ V, (nbr T U V v).card) hq]
  let H := hot T U V q
  have aux (v : ℕ) (hv : v ∈ V) : q*(nbr T U V v).card ≤
      V.card + q*V.card*(if v ∈ H then 1 else 0) := by
    split
    · rw [mul_one]
      exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le ..))
    · rename_i hn
      exact le_add_right (le_of_not_ge fun h1 ↦ hn (mem_filter.mpr ⟨hv,h1⟩))
  have hh : V.filter (· ∈ H) = H := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun hv ↦ (mem_filter.mp hv).1))
  have ht := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_boole,
    Nat.cast_id, hh] at ht
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero he)
  change _ ≤ q * H.card * V.card
  linarith only [hs, ht]

#print axioms Seeds.many_hot
end Erdos41
