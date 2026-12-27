module

public import Erdos41.Capacity

/-! A positive lower density for the unit capacity problem over the real interval [0,1]. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

private theorem raw_bound {b : Bool} {t : ℤ} {S : Finset Triple}
    (h : ∀ p ∈ S, (p.1 : ℤ) + p.2.1 + signed b p.2.2 = t) :
    ∑ p ∈ S, weight p.1 * weight p.2.1 * weight p.2.2 ≤ 2^44 := by
  let B := S.sup (fun p ↦ max p.1 (max p.2.1 p.2.2))
  let I := range (B+1)
  have hsub : S ⊆ I ×ˢ (I ×ˢ I) := by
    intro p hp
    have hb := le_sup (f := fun p : Triple ↦ max p.1 (max p.2.1 p.2.2)) hp
    change max p.1 (max p.2.1 p.2.2) ≤ B at hb
    simp [I]
    omega
  let g := fun p : Triple ↦ if (p.1 : ℤ) + p.2.1 + signed b p.2.2 = t
    then weight p.1 * weight p.2.1 * weight p.2.2 else 0
  calc
    _ = ∑ p ∈ S, g p := sum_congr rfl fun p hp ↦ (ite_eq_left (h _ hp)).symm
    _ ≤ ∑ p ∈ I ×ˢ (I ×ˢ I), g p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ ?_
      unfold g
      split
      · exact mul_nonneg (mul_nonneg (weight_bounds _).1 (weight_bounds _).1) (weight_bounds _).1
      · exact le_rfl
    _ = triples weight B false false b t := by
      simp only [sum_product]
      rfl
    _ ≤ 2^44 := by
      refine (weight_triples ..).trans ?_
      norm_num [C]

private theorem square_bound (S : Finset ℕ) : ∑ x ∈ S, weight x ^ 2 ≤ 2^44 := by
  have h2 : weight 2 = 1 := by
    have h0 : 2 ∈ (shell 0).set := by
      have hn : (shell 0).set.Nonempty := card_pos.mp (by rw [(shell 0).sparse.size]; simp)
      obtain ⟨x,hx⟩ := hn
      have hl := (shell 0).sparse.loc _ hx
      norm_num at hl
      rwa [show 2 = x by omega]
    rw [weight_at h0]
    simp [amp]
  let f := fun x : ℕ ↦ (2,x,x)
  have h := raw_bound (S := S.image f) (b := true) (t := 2) (by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    simp [f, signed])
  rw [sum_image (by intro x _ y _; simp [f])] at h
  simpa [f, h2, sq] using h

private theorem pair_bound (S : Finset Triple)
    (hx : Set.InjOn (fun p : Triple ↦ p.1) S)
    (hz : Set.InjOn (fun p : Triple ↦ p.2.2) S) :
    ∑ p ∈ S, weight p.1 * weight p.2.2 ≤ 2^44 := by
  have h1 := square_bound (S.image fun p ↦ p.1)
  have h2 := square_bound (S.image fun p ↦ p.2.2)
  rw [sum_image hx] at h1
  rw [sum_image hz] at h2
  have h3 : 0 ≤ ∑ p ∈ S, (weight p.1 - weight p.2.2)^2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h3
  linarith

def scale : ℝ := 1 / 2^24
def model (x : ℕ) : ℝ := scale * weight x

private theorem repeated_bound {b : Bool} {t : ℤ} {S : Finset Triple}
    (h : ∀ p ∈ S, Fiber b t p)
    (hd : ∀ p ∈ S, p.1 ≠ p.2.2)
    (hr : (∀ p ∈ S, p.1 = p.2.1) ∨ (∀ p ∈ S, p.2.1 = p.2.2)) :
    ∑ p ∈ S, cost model p ≤ scale^2 * 2^44 := by
  have key {p q : Triple} (hp : p ∈ S) (hq : q ∈ S)
      (he : p.1 = q.1 ∨ p.2.2 = q.2.2) : p = q := by
    have h1 := h _ hp
    have h2 := h _ hq
    rcases hr with hh | hh <;>
      have ep := hh _ hp <;> have eq := hh _ hq <;>
      cases b <;> simp [Fiber, signed] at h1 h2 <;>
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have hp := pair_bound S (fun _ hp _ hq he ↦ key hp hq (.inl he))
    (fun _ hp _ hq he ↦ key hp hq (.inr he))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (sq_nonneg scale))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun p hp ↦ ?_)
  have hset : ({p.1,p.2.1,p.2.2} : Finset ℕ) = {p.1,p.2.2} := by
    rcases hr with hh | hh <;> simp [hh _ hp]
  rw [cost, hset, prod_insert (by simpa using hd _ hp), prod_singleton]
  unfold model
  ring

private theorem diagonal_bound {b : Bool} {t : ℤ} {S : Finset Triple}
    (h : ∀ p ∈ S, Fiber b t p) (hd : ∀ p ∈ S, p.1 = p.2.2) :
    ∑ p ∈ S, cost model p ≤ scale := by
  have hs : S.card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    have h1 := h _ hp
    have h2 := h _ hq
    have ep := hd _ hp
    have eq := hd _ hq
    cases b <;> simp [Fiber, signed] at h1 h2 <;>
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have h0 : 0 ≤ scale := by unfold scale; positivity
  refine (sum_le_card_nsmul S _ scale (fun p hp ↦ ?_)).trans ?_
  · have h1 := h _ hp
    have ep := hd _ hp
    have ey : p.2.1 = p.2.2 := by cases b <;> simp [Fiber] at h1 <;> omega
    simpa [cost, ep, ey, model] using mul_le_of_le_one_right h0 (weight_bounds p.2.2).2
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left h0 (by exact_mod_cast hs)

private theorem distinct_bound {b : Bool} {t : ℤ} {S : Finset Triple}
    (h : ∀ p ∈ S, Fiber b t p) (hd : ∀ p ∈ S, p.1 ≠ p.2.2)
    (hl : ∀ p ∈ S, p.1 ≠ p.2.1) (hr : ∀ p ∈ S, p.2.1 ≠ p.2.2) :
    ∑ p ∈ S, cost model p ≤ scale^3 * 2^44 := by
  have h0 : 0 ≤ scale := by unfold scale; positivity
  have hb := raw_bound (S := S) (b := b) (t := t) (fun p hp ↦ (h p hp).2.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ scale^3))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun p hp ↦ ?_)
  rw [cost, prod_insert (by simp [hd _ hp, hl _ hp]), prod_insert (by simpa using hr _ hp),
    prod_singleton]
  unfold model
  ring

theorem model_capacity : Capacity model := by
  intro b t S h
  let D := S.filter (fun p ↦ p.1 ≠ p.2.2)
  let L := D.filter (fun p ↦ p.1 ≠ p.2.1)
  have hd : ∀ p ∈ D, p.1 ≠ p.2.2 := fun _ hp ↦ (mem_filter.mp hp).2
  have hD : ∀ p ∈ D, Fiber b t p := fun _ hp ↦ h _ (mem_filter.mp hp).1
  have hl : ∀ p ∈ L, p.1 ≠ p.2.1 := fun _ hp ↦ (mem_filter.mp hp).2
  have hL : ∀ p ∈ L, Fiber b t p := fun _ hp ↦ hD _ (mem_filter.mp hp).1
  have hdL : ∀ p ∈ L, p.1 ≠ p.2.2 := fun _ hp ↦ hd _ (mem_filter.mp hp).1
  rw [← sum_filter_add_sum_filter_not S (fun p ↦ p.1 = p.2.2),
    ← sum_filter_add_sum_filter_not D (fun p ↦ p.1 = p.2.1),
    ← sum_filter_add_sum_filter_not L (fun p ↦ p.2.1 = p.2.2)]
  refine (add_le_add (diagonal_bound (b := b) (t := t)
    (fun _ hp ↦ h _ (mem_filter.mp hp).1) (fun _ hp ↦ (mem_filter.mp hp).2))
    (add_le_add (repeated_bound (b := b) (t := t)
      (fun _ hp ↦ hD _ (mem_filter.mp hp).1) (fun _ hp ↦ hd _ (mem_filter.mp hp).1)
      (.inl fun _ hp ↦ (mem_filter.mp hp).2))
    (add_le_add (repeated_bound (b := b) (t := t)
      (fun _ hp ↦ hL _ (mem_filter.mp hp).1) (fun _ hp ↦ hdL _ (mem_filter.mp hp).1)
      (.inr fun _ hp ↦ (mem_filter.mp hp).2))
    (distinct_bound (b := b) (t := t) (fun _ hp ↦ hL _ (mem_filter.mp hp).1)
      (fun _ hp ↦ hdL _ (mem_filter.mp hp).1) (fun _ hp ↦ hl _ (mem_filter.mp hp).1)
      (fun _ hp ↦ (mem_filter.mp hp).2))))).trans ?_
  norm_num [scale]

theorem model_spec :
    model 0 = 0 ∧ (∀ x, 0 ≤ model x ∧ model x ≤ 1) ∧ Capacity model ∧
      ∀ N : ℕ, 16777216 ≤ N →
        (N:ℝ) ≤ 2^120 * (count model N)^3 ∧ (count model N)^3 ≤ 8*N := by
  have h0 : 0 ≤ scale := by norm_num [scale]
  have h1 : scale ≤ 1 := by norm_num [scale]
  refine ⟨by simp [model, weight_zero], fun x ↦
    ⟨mul_nonneg h0 (weight_bounds x).1,
      (mul_le_of_le_one_right h0 (weight_bounds x).2).trans h1⟩, model_capacity, ?_⟩
  intro N hN
  obtain ⟨hl, hu⟩ := growth N (by rwa [Q_def])
  have hm : count model N = scale * count weight N := by simp [count, model, mul_sum]
  rw [hm, mul_pow]
  constructor
  · rw [← mul_assoc, show (2:ℝ)^120 * scale^3 = (Q:ℝ)^2 by norm_num [scale, Q_def]]
    exact hl
  · refine le_trans ?_ hu
    have hn : 0 ≤ count weight N := sum_nonneg fun _ _ ↦ (weight_bounds _).1
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0 h1)

theorem relaxed :
    ∃ w : ℕ → ℝ, w 0 = 0 ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ Capacity w ∧
      ∀ N : ℕ, 16777216 ≤ N →
        (N:ℝ) ≤ 2^120 * (count w N)^3 ∧ (count w N)^3 ≤ 8*N :=
  ⟨model, model_spec⟩

#print axioms relaxed
end Erdos41
