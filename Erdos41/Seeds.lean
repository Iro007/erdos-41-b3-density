module

public import Erdos41.Energy
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset

/-! Two disjoint seeds of a set with unique triple sums. The translates
indexed by the remaining points are disjoint. Arbitrary distinct translates
have bounded intersection. -/

@[expose] public section
namespace Erdos41
open Finset

/-- The only consequence of triple uniqueness needed for the counting argument. -/
def Clean (A : Finset ℕ) : Prop :=
  ∀ ⦃a b c x y z⦄, a ∈ A → b ∈ A → c ∈ A → x ∈ A → y ∈ A → z ∈ A →
    a+b+c = x+y+z → a = x ∨ a = y ∨ a = z

variable {A T U : Finset ℕ}

theorem Clean.subset (h : Clean A) (hS : T ⊆ A) : Clean T :=
  fun _ _ _ _ _ _ ha hb hc hx hy hz ↦ h (hS ha) (hS hb) (hS hc) (hS hx) (hS hy) (hS hz)

theorem Clean.pair (h : Clean A) {a b x y : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (he : a+b = x+y) : a = x ∨ a = y := by
  rcases h ha hb hx hx hy hx (by omega) with he | he | he <;> simp [he]

theorem Clean.diff (h : Clean A) {a b x y : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : a ≠ b) (he : a+y = x+b) : a = x :=
  (h.pair ha hy hx hb he).resolve_right hne

def translates (T U : Finset ℕ) (v : ℕ) :=
  (T ×ˢ U).image fun p ↦ v+p.1+p.2

theorem mem_translates {v q : ℕ} : q ∈ translates T U v ↔
    ∃ x ∈ T, ∃ y ∈ U, v+x+y = q := by
  simp [translates, and_assoc]

structure Seeds (T U : Finset ℕ) (r X : ℕ) : Prop where
  sizeT : T.card = r
  sizeU : U.card = r
  small : T ∪ U ⊆ range X
  separate : Disjoint T U
  clean : Clean (T ∪ U)

variable {r X : ℕ}

theorem Seeds.card (h : Seeds T U r X) (v : ℕ) : (translates T U v).card = r^2 := by
  rw [translates, card_image_of_injOn, card_product, h.sizeT, h.sizeU, pow_two]
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hz,hw⟩ := mem_product.mp hq
  dsimp at he
  have heq := (h.clean.pair (mem_union_left U hx) (mem_union_right T hy)
    (mem_union_left U hz) (mem_union_right T hw) (by omega)).resolve_right
      (fun h1 ↦ disjoint_left.mp h.separate hx (h1.symm ▸ hw))
  exact Prod.ext heq (by dsimp; omega)

theorem Seeds.small_shift (h : Seeds T U r X) {v : ℕ} (hv : v ∈ range X) :
    translates T U v ⊆ range (3*X) := by
  intro q hq
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_translates.mp hq
  have := mem_range.mp (h.small (mem_union_left U hx))
  have := mem_range.mp (h.small (mem_union_right T hy))
  have := mem_range.mp hv
  rw [mem_range]
  omega

theorem Clean.disjoint_shifts (h : Clean A) (ht : T ⊆ A) (hu : U ⊆ A)
    {v w : ℕ} (hv : v ∈ A \ (T ∪ U)) (hw : w ∈ A \ (T ∪ U)) (hne : v ≠ w) :
    Disjoint (translates T U v) (translates T U w) := by
  refine disjoint_left.mpr fun q hvq hwq ↦ ?_
  obtain ⟨x,hx,y,hy,hq⟩ := mem_translates.mp hvq
  obtain ⟨z,hz,u,hut,hq'⟩ := mem_translates.mp hwq
  obtain ⟨hv',hv0⟩ := mem_sdiff.mp hv
  rcases h hv' (ht hx) (hu hy) (mem_sdiff.mp hw).1 (ht hz) (hu hut)
      (hq.trans hq'.symm) with e | e | e
  · exact hne e
  · exact hv0 (mem_union_left U (e.symm ▸ hz))
  · exact hv0 (mem_union_right T (e.symm ▸ hut))

/-- Encode an overlap by its first T-coordinate, except that a common
U-coordinate is encoded by that coordinate instead. -/
theorem Seeds.overlap (h : Seeds T U r X) {v w : ℕ} (hvw : v ≠ w) :
    (translates T U v ∩ translates T U w).card ≤ 2*r := by
  classical
  let F := translates T U v ∩ translates T U w
  have witness (q : ℕ) (hq : q ∈ F) :
      ∃ x y z u, x ∈ T ∧ y ∈ U ∧ z ∈ T ∧ u ∈ U ∧ v+x+y = q ∧ w+z+u = q := by
    obtain ⟨a,b⟩ := mem_inter.mp hq
    obtain ⟨x,hx,y,hy,h1⟩ := mem_translates.mp a
    obtain ⟨z,hz,u,hu,h2⟩ := mem_translates.mp b
    exact ⟨x,y,z,u,hx,hy,hz,hu,h1,h2⟩
  choose! x y z u ha using witness
  let code (q : ℕ) : ℕ ⊕ ℕ := if y q = u q then .inr (y q) else .inl (x q)
  have helper {a b : ℕ} (h1 : a ∈ T) (h2 : b ∈ U) : a ≠ b := by
    rintro rfl
    exact disjoint_left.mp h.separate h1 h2
  rw [two_mul, ← h.sizeT, show T.card + T.card = (T.disjSum U).card by
    rw [card_disjSum, h.sizeT, h.sizeU]]
  apply card_le_card_of_injOn code
  · intro q hq
    obtain ⟨hx,hy,_⟩ := ha q hq
    simp only [code, mem_coe]
    split <;> simp [hx,hy]
  intro q hq p hp he
  obtain ⟨hx,hy,hz,hu,hv,hw⟩ := ha q hq
  obtain ⟨hx',hy',hz',hu',hv',hw'⟩ := ha p hp
  dsimp only [code] at he
  split at he <;> split at he <;> simp at he
  · have := h.clean.diff (mem_union_left U hx) (mem_union_left U hz)
      (mem_union_left U hx') (mem_union_left U hz') (by omega) (by omega)
    omega
  · have heq := h.clean (mem_union_left U hz') (mem_union_right T hy)
      (mem_union_right T hu') (mem_union_left U hz) (mem_union_right T hy')
      (mem_union_right T hu) (by omega)
    have := helper hz' hy'
    have := helper hz' hu
    have := h.clean.diff (mem_union_right T hy) (mem_union_right T hu)
      (mem_union_right T hy') (mem_union_right T hu') (by assumption) (by omega)
    omega

#print axioms Seeds.overlap
end Erdos41
