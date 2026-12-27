module

public import Erdos41.Levels

/-! Every layer is supported on a tree with gaps at all intermediate scales. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

structure Sparse (S : Finset ℕ) (n : ℕ) : Prop where
  size : S.card = R^n
  loc : ∀ x ∈ S, 2*Q^n ≤ x ∧ x < 3*Q^n
  gap : ∀ x ∈ S, ∀ y ∈ S, ∀ k < n, y < x+Q^k ∨ x+7*Q^k < y

theorem Sparse.start : Sparse {2} 0 := by
  constructor <;> simp

private theorem bottom {S : Finset ℕ} {n : ℕ} (h : Sparse S n) (z : ℕ → Offset)
    {p q x y : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hx : x ∈ kids p (z p))
    (hy : y ∈ kids q (z q)) : y < x+1 ∨ x+7 < y := by
  by_cases heq : p = q
  · subst q
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    unfold child
    omega
  have h0 : 0 < n := by
    by_contra! hn
    have hp' := h.loc _ hp
    have hq' := h.loc _ hq
    simp [Nat.eq_zero_of_le_zero hn] at hp' hq'
    omega
  have hgap := h.gap _ hp _ hq 0 h0
  have h1 := kids_range hx
  have h2 := kids_range hy
  rw [Q_def] at h1 h2
  rw [pow_zero] at hgap
  omega

theorem Sparse.step {S : Finset ℕ} {n : ℕ} (h : Sparse S n) (z : ℕ → Offset) :
    Sparse (next S z) (n+1) := by
  constructor
  · rw [next_card, h.size, pow_succ]
  · intro x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
    have hl := h.loc p hp
    have hr := kids_range hx
    rw [pow_succ']
    generalize Q^n = t at hl ⊢
    rw [Q_def] at hr ⊢
    omega
  · intro x hx y hy k hk
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := mem_biUnion.mp hy
    cases k with
    | zero => simpa using bottom h z hp hq hx hy
    | succ k =>
      have h1 := kids_range hx
      have h2 := kids_range hy
      have hg := h.gap _ hp _ hq k (by omega)
      rw [pow_succ']
      generalize Q^k = t at hg ⊢
      rw [Q_def] at h1 h2 ⊢
      omega

def points (S : Finset ℕ) (w : ℝ) : Weight :=
  ∑ x ∈ S, single (x:ℤ) w

theorem level_end (S : Finset ℕ) (n : ℕ) :
    level S n n = points S (amp n n) := by
  simp [level, profile, block, points]

structure Layer (n : ℕ) where
  set : Finset ℕ
  sparse : Sparse set n
  increments : ℕ → Weight
  bound : ∀ s ≤ n, Estimate (increments s) n s
  total : ∑ s ∈ range (n+1), increments s = points set (amp n n)

private theorem exists_level (n s : ℕ) (hs : s ≤ n) :
    ∃ S, Sparse S s ∧ ∃ f : ℕ → Weight,
      (∀ i ≤ s, Estimate (f i) n i) ∧ ∑ i ∈ range (s+1), f i = level S n s := by
  induction s with
  | zero =>
    refine ⟨{2}, Sparse.start, fun _ ↦ level {2} n 0, ?_, by simp⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact level_start n
  | succ s ih =>
    obtain ⟨S, h, f, hf, hsum⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := refine_level hs h.size
    let v := level (next S z) n (s+1) - level S n s
    refine ⟨_, h.step z, Function.update f (s+1) v, ?_, ?_⟩
    · intro i hi
      by_cases he : i = s+1
      · subst i
        rw [Function.update_self]
        exact hz
      · rw [Function.update_of_ne he]
        exact hf i (by omega)
    · have he : ∑ i ∈ range (s+1), Function.update f (s+1) v i = ∑ i ∈ range (s+1), f i :=
        sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_range.mp hi).ne _ _
      rw [sum_range_succ, Function.update_self, he, hsum, add_sub_cancel]

theorem layer_exists (n : ℕ) : Nonempty (Layer n) := by
  obtain ⟨S, h, f, hf, hsum⟩ := exists_level n n le_rfl
  exact ⟨⟨S, h, f, hf, hsum.trans (level_end ..)⟩⟩

def shell (n : ℕ) : Layer n := Classical.choice (layer_exists n)

def layer (n : ℕ) : Weight := points (shell n).set (amp n n)

#print axioms layer_exists
end Erdos41
