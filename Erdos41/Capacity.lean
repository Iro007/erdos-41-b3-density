module

public import Erdos41.Fractional
public import Mathlib.Data.Multiset.Sort

/-! Capacities on triples. Each distinct selected integer is charged once,
including in representations with repeated summands. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- As in Google DeepMind's Formal Conjectures, Erdős problem 41. -/
def NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

abbrev Triple := ℕ × ℕ × ℕ

/-- The two fibers are x ≤ y ≤ z with x+y+z=t, and x ≤ y with
x+y-z=t and no cancellation. -/
def Fiber (b : Bool) (t : ℤ) (p : Triple) : Prop :=
  p.1 ≤ p.2.1 ∧
  (if b then p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 else p.2.1 ≤ p.2.2) ∧
  (p.1 : ℤ) + p.2.1 + signed b p.2.2 = t

/-- Probability that every entry is selected under independent sampling. -/
def cost (w : ℕ → ℝ) (p : Triple) : ℝ :=
  ∏ x ∈ ({p.1, p.2.1, p.2.2} : Finset ℕ), w x

def Capacity (w : ℕ → ℝ) : Prop :=
  ∀ (b : Bool) (t : ℤ) (S : Finset Triple),
    (∀ p ∈ S, Fiber b t p) → ∑ p ∈ S, cost w p ≤ 1

def bits (A : Set ℕ) := A.indicator (fun _ ↦ (1 : ℝ))

private theorem entries {A : Set ℕ} {p : Triple} (h0 : cost (bits A) p ≠ 0) :
    p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A := by
  have aux (x : ℕ) (hx : x ∈ ({p.1, p.2.1, p.2.2} : Finset ℕ)) : x ∈ A := by
    by_contra hn
    exact h0 (prod_eq_zero hx (Set.indicator_of_notMem hn _))
  exact ⟨aux _ (by simp), aux _ (by simp), aux _ (by simp)⟩

private theorem cost_bits (A : Set ℕ) (p : Triple)
    (h : p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A) : cost (bits A) p = 1 := by
  obtain ⟨hx, hy, hz⟩ := h
  refine prod_eq_one fun x h ↦ Set.indicator_of_mem ?_ _
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> assumption

private theorem ordered_unique {A : Set ℕ} (h : NtupleCondition A 3) {b : Bool} {t : ℤ}
    {p q : Triple} (hp : Fiber b t p) (hq : Fiber b t q)
    (ip : cost (bits A) p ≠ 0) (iq : cost (bits A) q ≠ 0) : p = q := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  obtain ⟨hx,hy,hz⟩ := entries ip
  obtain ⟨hu,hv,hw⟩ := entries iq
  dsimp at hx hy hz hu hv hw
  have eq {r s : ℕ} (hr : r ∈ A) (hs : s ∈ A)
      (he : x+y+r = u+v+s) : ({x,y,r} : Multiset ℕ) = {u,v,s} := by
    apply h
    · simpa using And.intro hx (And.intro hy hr)
    · simpa using And.intro hu (And.intro hv hs)
    · simp
    · simp
    · simpa [add_assoc] using he
  cases b <;> simp [Fiber, signed] at hp hq
  · have hm := eq hz hw (by omega)
    have h1 : x ∈ ({u,v,w} : Multiset ℕ) := hm ▸ (by simp : x ∈ ({x,y,z} : Multiset ℕ))
    have h2 : u ∈ ({x,y,z} : Multiset ℕ) := hm.symm ▸ (by simp : u ∈ ({u,v,w} : Multiset ℕ))
    have h3 : z ∈ ({u,v,w} : Multiset ℕ) := hm ▸ (by simp : z ∈ ({x,y,z} : Multiset ℕ))
    have h4 : w ∈ ({x,y,z} : Multiset ℕ) := hm.symm ▸ (by simp : w ∈ ({u,v,w} : Multiset ℕ))
    simp at h1 h2 h3 h4
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · have hm := eq hw hz (by omega)
    have h1 : z ∈ ({x,y,w} : Multiset ℕ) := hm.symm ▸ (by simp : z ∈ ({u,v,z} : Multiset ℕ))
    have h2 : u ∈ ({x,y,w} : Multiset ℕ) := hm.symm ▸ (by simp : u ∈ ({u,v,z} : Multiset ℕ))
    have h3 : x ∈ ({u,v,z} : Multiset ℕ) := hm ▸ (by simp : x ∈ ({x,y,w} : Multiset ℕ))
    simp at h1 h2 h3
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem NtupleCondition.capacity {A : Set ℕ} (h : NtupleCondition A 3) : Capacity (bits A) := by
  intro b t S hS
  by_cases he : ∃ p ∈ S, cost (bits A) p ≠ 0
  · obtain ⟨p, hp, h1⟩ := he
    rw [sum_eq_single_of_mem p hp, cost_bits _ _ (entries h1)]
    intro q hq hne
    by_contra h2
    exact hne (ordered_unique h (hS _ hq) (hS _ hp) h2 h1)
  · rw [sum_eq_zero fun p hp ↦ Classical.byContradiction fun h1 ↦ he ⟨p,hp,h1⟩]
    exact zero_le_one

theorem ordered_triple {I : Multiset ℕ} (h : I.card = 3) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ I = {x,y,z} := by
  obtain ⟨x,y,z,he⟩ := List.length_eq_three.mp
    ((Multiset.length_sort (s := I) (· ≤ ·)).trans h)
  have hs := I.pairwise_sort (· ≤ ·)
  have hi := I.sort_eq (· ≤ ·)
  rw [he] at hs hi
  simp at hs
  exact ⟨x,y,z,hs.1.1,hs.2,hi.symm⟩

theorem capacity_iff (A : Set ℕ) : Capacity (bits A) ↔ NtupleCondition A 3 := by
  refine ⟨?_, NtupleCondition.capacity⟩
  intro h I J hI hJ hi hj he
  obtain ⟨x,y,z,hxy,hyz,rfl⟩ := ordered_triple hi
  obtain ⟨u,v,w,huv,hvw,rfl⟩ := ordered_triple hj
  simp at hI hJ he
  have hp : cost (bits A) (x,y,z) = 1 := cost_bits _ _ hI
  have hq : cost (bits A) (u,v,w) = 1 := cost_bits _ _ hJ
  have hsum := h false (x+y+(z:ℤ)) {(x,y,z), (u,v,w)} (by
    intro p h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨hxy,hyz,rfl⟩
    · obtain rfl := mem_singleton.mp h
      exact ⟨huv,hvw,by simp [signed]; omega⟩)
  by_cases hd : (x,y,z) = (u,v,w)
  · simpa using congrArg (fun p : Triple ↦ ({p.1,p.2.1,p.2.2} : Multiset ℕ)) hd
  rw [sum_insert (by simpa using hd), sum_singleton, hp, hq] at hsum
  norm_num at hsum

#print axioms capacity_iff
end Erdos41
