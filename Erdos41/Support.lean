module

public import Erdos41.Relaxation
public import Erdos41.Finite

/-! A single fractional model at the cube-root scale in which every
indicator solution on its support has a strictly smaller exponent. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset SparseSupport

set_option exponentiation.threshold 1024

theorem NtupleCondition.clean {A : Set ℕ} (h : NtupleCondition A 3)
    {S : Finset ℕ} (hs : ∀ x ∈ S, x ∈ A) : Clean S := by
  intro a b c x y z ha hb hc hx hy hz he
  have hm : ({a,b,c} : Multiset ℕ) = {x,y,z} := by
    apply h
    · simpa using And.intro (hs _ ha) (And.intro (hs _ hb) (hs _ hc))
    · simpa using And.intro (hs _ hx) (And.intro (hs _ hy) (hs _ hz))
    · simp
    · simp
    · simpa [add_assoc] using he
  have : a ∈ ({x,y,z} : Multiset ℕ) := hm ▸ (by simp : a ∈ ({a,b,c} : Multiset ℕ))
  simpa using this

private def envelope (n : ℕ) := 2^(8*n-n/16)

private theorem envelope_sum (p : ℕ) : ∑ n ∈ range (p+1), envelope n ≤ 2*envelope p := by
  induction p with
  | zero => simp [envelope]
  | succ p ih =>
    have he : 2*envelope p ≤ envelope (p+1) := by
      unfold envelope
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [sum_range_succ]
    omega

private theorem envelope_power (p : ℕ) :
    envelope p ^ 384 ≤ 2^384 * (Q^p)^127 := by
  rw [envelope,Q_pow,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem shell_bound {S : Finset ℕ} (h : Clean S) (n : ℕ) :
    (S ∩ (shell n).set).card ≤ R^1024 * envelope n := by
  by_cases hn : 1024 ≤ n
  · have ht := (shell n).small hn _ (inter_subset_right (s₁ := S)) (h.subset inter_subset_left)
    rw [target_eq hn] at ht
    exact ht.le.trans (Nat.le_mul_of_pos_left _ (pow_pos R_pos _))
  calc
    _ ≤ (shell n).set.card := card_le_card inter_subset_right
    _ = R^n := (shell n).sparse.size
    _ ≤ R^1024 := Nat.pow_le_pow_right R_pos (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private theorem positive_in_shell {x : ℕ} (h : 0 < model x) : ∃ n, x ∈ (shell n).set := by
  by_contra he
  have hz : weight x = 0 := by
    rw [weight_exact]
    exact sum_eq_zero fun i _ ↦ ite_eq_right (fun hi ↦ he ⟨i,hi⟩)
  simp [model,hz] at h

private theorem support_count {A : Set ℕ} (h : NtupleCondition A 3)
    (ha : ∀ x ∈ A, 0 < model x) {p N : ℕ} (hp : N < Q^(p+1)) :
    tally A N ≤ 2 * R^1024 * envelope p := by
  classical
  have hf : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc ..).subset Set.inter_subset_right
  let S := hf.toFinset
  have hs {x : ℕ} (hx : x ∈ S) : x ∈ A ∧ 1 ≤ x ∧ x ≤ N :=
    hf.mem_toFinset.mp hx
  have hc : Clean S := h.clean fun _ hx ↦ (hs hx).1
  have cover : S ⊆ (range (p+1)).biUnion fun n ↦ S ∩ (shell n).set := by
    intro x hx
    obtain ⟨hA,_,hxN⟩ := hs hx
    obtain ⟨n,hn⟩ := positive_in_shell (ha x hA)
    refine mem_biUnion.mpr ⟨n,mem_range.mpr ?_,mem_inter.mpr ⟨hx,hn⟩⟩
    by_contra! hle
    have := Q_le hle
    have := (shell n).sparse.loc _ hn
    omega
  rw [tally, Set.ncard_eq_toFinset_card _ hf]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun n _ ↦ shell_bound hc n).trans ?_
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left _ (envelope_sum p)).trans_eq (by ring)

/-- A uniform power saving, simultaneously for all B₃ subsets of the support. -/
theorem support_power {A : Set ℕ} (h : NtupleCondition A 3)
    (ha : ∀ x ∈ A, 0 < model x) (N : ℕ) (hN : 1 ≤ N) :
    tally A N ^ 384 ≤ (4*R^1024)^384 * N^127 := by
  classical
  have hex : ∃ n : ℕ, N < Q^n :=
    ⟨N,Nat.lt_pow_self (by have := Q_big; omega)⟩
  let p := Nat.find hex - 1
  have h0 : 0 < Nat.find hex := by
    by_contra! he
    have := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at this
    omega
  have hlt : N < Q^(p+1) := by
    rw [show p+1 = Nat.find hex by unfold p; omega]
    exact Nat.find_spec hex
  have hle : Q^p ≤ N := le_of_not_gt (Nat.find_min hex (by unfold p; omega))
  refine (Nat.pow_le_pow_left (support_count h ha hlt) 384).trans ?_
  rw [mul_pow]
  calc
    _ ≤ (2*R^1024)^384 * (2^384 * N^127) :=
      Nat.mul_le_mul_left _ ((envelope_power p).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)))
    _ = _ := by rw [← mul_assoc, ← mul_pow, show 2*R^1024*2 = 4*R^1024 by ring]

theorem support_gap :
    ∃ (w : ℕ → ℝ) (K : ℕ), w 0 = 0 ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ Capacity w ∧
      (∀ N : ℕ, 16777216 ≤ N →
        (N:ℝ) ≤ 2^120 * (count w N)^3 ∧ (count w N)^3 ≤ 8*N) ∧
      ∀ A : Set ℕ, NtupleCondition A 3 → (∀ x ∈ A, 0 < w x) →
        ∀ N : ℕ, 1 ≤ N → tally A N ^ 384 ≤ K * N^127 := by
  obtain ⟨h0,hb,hc,hg⟩ := model_spec
  exact ⟨model,(4*R^1024)^384,h0,hb,hc,hg,fun _ h ha ↦ support_power h ha⟩

#print axioms support_gap
end Erdos41
