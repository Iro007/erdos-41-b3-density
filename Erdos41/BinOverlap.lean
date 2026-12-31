module

public import Erdos41.Windows

/-! A discrete overlap estimate at two resolutions. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- No subinterval of length h has more than 5/4 times its proportional share. -/
def ThinAt (S : Finset ℕ) (w h : ℕ) : Prop :=
  ∀ U ⊆ S, ∀ y : ℕ, (∀ u ∈ U, y ≤ u ∧ u < y+h) → 4*w*U.card ≤ 5*h*S.card

private theorem bin_cost {w h L m : ℕ} (hw : 0 < w) (hL : 3*L*h ≤ 4*w)
    (u v : ℕ → ℕ) (hu : ∑ i ∈ range L, u i = m) (hv : ∑ i ∈ range L, v i = m)
    (cu : ∀ i, 4*w*u i ≤ 5*h*m) (cv : ∀ i, 4*w*v i ≤ 5*h*m) :
    h*m^2 ≤ 3*w*∑ i ∈ range L, u i*v i := by
  have cross {x y z : ℕ} (hx : x ≤ z) (hy : y ≤ z) : z*(x+y) ≤ z^2+x*y := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hx
    rw [hd] at hy ⊢
    linarith only [Nat.mul_le_mul_left d hy]
  have point (i : ℕ) (_ : i ∈ range L) :
      (5*h*m)*(4*w)*(u i+v i) ≤ (5*h*m)^2+(4*w)^2*(u i*v i) := by
    linarith only [cross (cu i) (cv i)]
  have total := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, hu, hv, sum_add_distrib, sum_const, smul_eq_mul,
      card_range, ← mul_sum] at total
  apply Nat.le_of_mul_le_mul_left _ hw
  linarith only [total, Nat.mul_le_mul_right (h*m^2) hL, Nat.zero_le (w*h*m^2)]

private theorem cell_bounds (n i h : ℕ) (hh : 0 < h) (hi : n/h = i) :
    i*h ≤ n ∧ n < i*h+h := by
  have he := Nat.div_add_mod n h
  rw [hi, mul_comm h i] at he
  have := Nat.mod_lt n hh
  omega

/-- Match S with its translate by a+h on cells of width h. An aligned
pair contributes to the one-sided window starting at a+b. -/
theorem bin_overlap {A : Set ℕ} {S : Finset ℕ} {x w h a : ℕ}
    (hS : ∀ b ∈ S, b ∈ A ∧ x ≤ b ∧ b < x+w) (hh : 0 < h)
    (hw : 16*h ≤ w) (ha : 8*a ≤ w) (hcap : ThinAt S w h) :
    h*S.card^2 ≤ 3*w*∑ b ∈ S, window A (a+b) (2*h) := by
  classical
  let L := (w+a+h)/h+1
  have hL : 3*L*h ≤ 4*w := by
    have bound : L*h ≤ w+a+h+h := by
      dsimp [L]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    rw [Nat.mul_assoc]
    omega
  let cell (r b : ℕ) := (b-x+r)/h
  let U (r i : ℕ) := S.filter (fun b ↦ cell r b = i)
  have maps (r : ℕ) (hr : r ≤ a+h) (b : ℕ) (hb : b ∈ S) : cell r b ∈ range L := by
    obtain ⟨_,h1,h2⟩ := hS b hb
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : b-x+r ≤ w+a+h))
  have mass (r : ℕ) (hr : r ≤ a+h) : ∑ i ∈ range L, (U r i).card = S.card := by
    exact (card_eq_sum_card_fiberwise (f := cell r) (s := S) (t := range L) (maps r hr)).symm
  have cap (r i : ℕ) : 4*w*(U r i).card ≤ 5*h*S.card := by
    apply hcap _ (filter_subset ..) (x+i*h-r)
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    have hbx := (hS b hb).2.1
    have := cell_bounds (b-x+r) i h hh he
    omega
  refine (bin_cost (by omega : 0 < w) hL _ _ (mass (a+h) le_rfl)
    (mass 0 (Nat.zero_le _)) (cap (a+h)) (cap 0)).trans ?_
  apply Nat.mul_le_mul_left
  rw [← sum_fiberwise_of_maps_to (maps (a+h) le_rfl) (fun b ↦ window A (a+b) (2*h))]
  refine sum_le_sum fun i _ ↦ ?_
  change (U (a+h) i).card * (U 0 i).card ≤ ∑ b ∈ U (a+h) i, window A (a+b) (2*h)
  calc
    _ = ∑ _ ∈ U (a+h) i, (U 0 i).card := by simp
    _ ≤ _ := by
      refine sum_le_sum fun b hb ↦ ?_
      rw [window_eq]
      apply card_le_card
      intro c hc
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      obtain ⟨hc,ec⟩ := mem_filter.mp hc
      obtain ⟨hcA,hcx,_⟩ := hS c hc
      have hbx := (hS b hb).2.1
      have bc := cell_bounds (b-x+(a+h)) i h hh eb
      have cc := cell_bounds (c-x+0) i h hh ec
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),hcA⟩

#print axioms bin_overlap
end Erdos41
