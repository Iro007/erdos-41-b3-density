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

/-- A pair of different shifts with overlap at least r/q. -/
def richShift (T U : Finset ℕ) (r q : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 ≠ p.2 ∧ r ≤ q*(translates T U p.1 ∩ translates T U p.2).card then 1 else 0

private theorem rich_total (h : Seeds T U r X) (hr : 0 < r) (hV : V ⊆ range X)
    (hs : 6*X ≤ V.card*r^2) (hq : 12*X ≤ q*r^3) (hp : 0 < q) :
    V.card^2 ≤ 2*q*∑ p ∈ V ×ˢ V, richShift T U r q p := by
  let f (v w : ℕ) := (translates T U v ∩ translates T U w).card
  have row (v : ℕ) (hv : v ∈ V) : q*(∑ w ∈ V, f v w) ≤
      q*r^2 + V.card*r + 2*q*r*∑ w ∈ V, richShift T U r q (v,w) := by
    have point (w : ℕ) (_ : w ∈ V) : q*f v w ≤
        (if v = w then q*r^2 else 0) + r + 2*q*r*richShift T U r q (v,w) := by
      by_cases he : v = w
      · subst w; simp [f,h.card,richShift]
      rw [ite_eq_right he]
      by_cases big : r ≤ q*f v w
      · have one : richShift T U r q (v,w) = 1 := ite_eq_left ⟨he,big⟩
        rw [one]
        unfold f
        linarith only [Nat.mul_le_mul_left q (h.overlap he),hr]
      · omega
    have t := sum_le_sum point
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hv,
      sum_const, smul_eq_mul, ← mul_sum] at t
    exact t
  have t := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at t
  rw [sum_product]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q*r^4 by positivity)
  unfold f at t
  linarith only [Nat.mul_le_mul_left q (count_intersections h hV),
    Nat.mul_le_mul_left (3*X) t, Nat.mul_le_mul_right (q*V.card*r^2) hs,
    Nat.mul_le_mul_right (V.card^2*r) hq,
    Nat.mul_le_mul_right (q*r*∑ v ∈ V, ∑ w ∈ V, richShift T U r q (v,w)) hq]

/-- A single nonzero displacement gives large overlaps in many blocks. -/
theorem common_rich_shift {I : Finset ℕ} (hi : I.Nonempty) (hv : V.Nonempty)
    (T U : ℕ → Finset ℕ) (r X : ℕ → ℕ) (hp : 0 < q)
    (blocks : ∀ i ∈ I, Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧ V ⊆ range (X i) ∧
      6*X i ≤ V.card*(r i)^2 ∧ 12*X i ≤ q*(r i)^3) :
    ∃ p ∈ V ×ˢ V, p.1 ≠ p.2 ∧ I.card ≤ 2*q*∑ i ∈ I, richShift (T i) (U i) (r i) q p := by
  have b (i : ℕ) (hit : i ∈ I) :
      V.card^2 ≤ 2*q*∑ p ∈ V ×ˢ V, richShift (T i) (U i) (r i) q p := by
    obtain ⟨h,hr,hV,hs,hq⟩ := blocks i hit
    exact rich_total h hr hV hs hq hp
  have t := sum_le_sum b
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm, mul_sum] at t
  by_contra! hn
  have s : (∑ p ∈ V ×ˢ V, 2*q*∑ i ∈ I, richShift (T i) (U i) (r i) q p) <
      ∑ _ ∈ V ×ˢ V, I.card := by
    apply sum_lt_sum_of_nonempty (hv.product hv)
    intro p h
    by_cases ne : p.1 = p.2
    · simpa [richShift,ne] using card_pos.mpr hi
    exact hn p h ne
  rw [sum_const, smul_eq_mul, card_product] at s
  linarith only [t,s]

/-- Force a common shift between different classes, for example short intervals
labelled by their origins. -/
theorem rich_between {I : Finset ℕ} (hi : I.Nonempty) (hv : V.Nonempty)
    (T U : ℕ → Finset ℕ) (r X : ℕ → ℕ) (hp : 0 < q)
    (blocks : ∀ i ∈ I, Seeds (T i) (U i) (r i) (X i) ∧ 0 < r i ∧ V ⊆ range (X i) ∧
      6*X i ≤ V.card*(r i)^2 ∧ 12*X i ≤ q*(r i)^3)
    (f : ℕ → ℕ) (small : ∀ v ∈ V, 4*q*(V.filter fun w ↦ f v = f w).card ≤ V.card) :
    ∃ v ∈ V, ∃ w ∈ V, f v ≠ f w ∧
      I.card ≤ 4*q*∑ i ∈ I, richShift (T i) (U i) (r i) q (v,w) := by
  let g (v w : ℕ) := ∑ i ∈ I, richShift (T i) (U i) (r i) q (v,w)
  have b (i : ℕ) (hit : i ∈ I) :
      V.card^2 ≤ 2*q*∑ p ∈ V ×ˢ V, richShift (T i) (U i) (r i) q p := by
    obtain ⟨h,hr,hV,hs,hq⟩ := blocks i hit
    exact rich_total h hr hV hs hq hp
  have t := sum_le_sum b
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm, sum_product] at t
  by_contra! hn
  have row (v : ℕ) (h : v ∈ V) : 4*q*(∑ w ∈ V, g v w) < 2*V.card*I.card := by
    have point (w : ℕ) (hw : w ∈ V) : 4*q*g v w <
        I.card + 4*q*I.card*(if f v = f w then 1 else 0) := by
      by_cases he : f v = f w
      · have le : g v w ≤ ∑ _ ∈ I, 1 :=
          sum_le_sum fun i _ ↦ by unfold richShift; split <;> simp
        simp only [sum_const,smul_eq_mul,mul_one] at le
        rw [ite_eq_left he,mul_one]
        linarith only [Nat.mul_le_mul_left (4*q) le,card_pos.mpr hi]
      · rw [ite_eq_right he,mul_zero,add_zero]
        exact hn v h w hw he
    have s := sum_lt_sum_of_nonempty hv point
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_boole, Nat.cast_id] at s
    linarith only [s, Nat.mul_le_mul_right I.card (small v h)]
  have all := sum_lt_sum_of_nonempty hv row
  rw [← mul_sum,sum_const,smul_eq_mul] at all
  unfold g at all
  linarith only [t,all]

#print axioms rich_between
#print axioms common_rich_shift
#print axioms Seeds.many_hot
end Erdos41
