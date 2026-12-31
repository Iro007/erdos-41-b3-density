module

public import Erdos41.Spacing

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

def nearPoints (S : Finset ℕ) (d b : ℕ) :=
  S.filter fun c ↦ c < b+d ∧ b < c+d

/-- A maximal packing among the points with small neighborhoods covers them. -/
theorem few_sparse {A : Set ℕ} {S : Finset ℕ} {x n C d : ℕ}
    (hi : ∀ b ∈ S, b ∈ A ∧ x ≤ b ∧ b < x+n) (hl : ∀ b ∈ S, n ≤ b)
    (hd : 0 < d) (hf : ¬ Packed A C n d) (m : ℕ) :
    ∃ U : Finset ℕ, (C*U.card)^3 < n ∧
      (S.filter fun b ↦ (nearPoints S d b).card ≤ m).card ≤ U.card*m := by
  classical
  let B := S.filter fun b ↦ (nearPoints S d b).card ≤ m
  let good : Finset ℕ → Prop := fun U ↦ ∀ b ∈ U, ∀ c ∈ U, b < c → b+d ≤ c
  let F := B.powerset.filter good
  have spec (V : Finset ℕ) : V ∈ F ↔ V ⊆ B ∧ good V := by
    simp only [F, mem_filter, mem_powerset]
  obtain ⟨U,hu,hmax⟩ := exists_max_image F Finset.card ⟨∅,by simp [spec,good]⟩
  obtain ⟨sub,sep⟩ := (spec U).mp hu
  have us : U ⊆ S := sub.trans (filter_subset ..)
  refine ⟨U,lt_of_not_ge (fun h ↦ hf ⟨U,x,h,fun b hb ↦ hi b (us hb),
    fun b hb ↦ hl b (us hb),sep⟩),?_⟩
  have cover : B ⊆ U.biUnion (nearPoints S d) := by
    intro b hb
    by_contra hn
    have far (a : ℕ) (ha : a ∈ U) : b+d ≤ a ∨ a+d ≤ b := by
      by_contra! h
      exact hn (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨(mem_filter.mp hb).1,h.2,h.1⟩⟩)
    have bn : b ∉ U := fun h ↦ by have := far b h; omega
    have mem : insert b U ∈ F := by
      refine (spec _).mpr ⟨insert_subset hb sub,?_⟩
      intro a ha c hc lt
      rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hc with hc|hc
      · omega
      · have := far c hc; omega
      · have := far a ha; omega
      · exact sep a ha c hc lt
    have := hmax _ mem
    rw [card_insert_of_notMem bn] at this
    omega
  calc
    B.card ≤ _ := card_le_card cover
    _ ≤ ∑ b ∈ U, (nearPoints S d b).card := card_biUnion_le
    _ ≤ ∑ _ ∈ U, m := sum_le_sum fun b hb ↦ (mem_filter.mp (sub hb)).2
    _ = _ := by simp

/-- Almost every point in the same square-root packing has many neighbors
simultaneously at all critical radii. Counts include the point itself. -/
theorem clustered_packing {A : Set ℕ} {k : ℕ} (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k*(tally A N+1))^3) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
    ∃ L : ℕ, 1 ≤ L ∧ ∀ H : ℕ, L ≤ H → ∃ n : ℕ, H ≤ n ∧ n ≤ L*H ∧
    ∀ s : ℕ, (6*k)^3*s^2 ≤ n → ∃ (S : Finset ℕ) (x : ℕ), n ≤ (C*S.card)^3 ∧
      (∀ b ∈ S, b ∈ A ∧ x ≤ b ∧ b < x+n ∧ n ≤ b) ∧
      (∀ b ∈ S, ∀ c ∈ S, b < c → b+s ≤ c) ∧
      ∀ d : ℕ, n^2 ≤ (r*d)^3 →
        r*(S.filter fun b ↦ (nearPoints S d b).card ≤ m).card < S.card := by
  obtain ⟨C,hC,pack⟩ := square_root_packing hA hk hg
  refine ⟨C,hC,?_⟩
  intro m r hm hr
  let D := C*m*r
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos hC hm) hr
  obtain ⟨L,hL,fail⟩ := critical_packing_failure hA hk hg hD
  refine ⟨L,hL,?_⟩
  intro H hH
  obtain ⟨n,hn,hn',bad⟩ := fail H hH
  refine ⟨n,hn,hn',?_⟩
  intro s hs
  obtain ⟨S,x,mass,hi,hl,sep⟩ := pack n s (by omega) hs
  refine ⟨S,x,mass,fun b hb ↦ ⟨(hi b hb).1,(hi b hb).2.1,(hi b hb).2.2,hl b hb⟩,sep,?_⟩
  intro d hd
  have dp : 0 < d := by
    by_contra! hz
    simp [show d = 0 by omega,show n ≠ 0 by omega] at hd
  have dr : r ≤ D := Nat.le_mul_of_pos_left _ (Nat.mul_pos hC hm)
  obtain ⟨U,hu,hb⟩ := few_sparse hi hl dp
    (bad d (hd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right d dr) 3))) m
  have lt : D*U.card < C*S.card :=
    lt_of_not_ge fun h ↦ hu.not_ge (mass.trans (Nat.pow_le_pow_left h 3))
  by_contra! he
  apply lt.not_ge
  unfold D
  linarith only [Nat.mul_le_mul_left (C*r) hb, Nat.mul_le_mul_left C he]

#print axioms clustered_packing
end Erdos41
