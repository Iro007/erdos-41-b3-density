module

public import Erdos41.BinOverlap
public import Erdos41.DifferenceWindows

/-! A density increment for separated pieces of a B3 set. We keep the
separation fixed when passing to a denser subinterval. No relation between
the locations of the different pieces is needed. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- A piece at scale n, with length w, spacing d and filling ratio at
least p/q. Its elements are at least w, so smaller elements can label it. -/
structure SpacedPiece (A : Set ℕ) (C p q n : ℕ) (S : Finset ℕ) (x w d : ℕ) : Prop where
  lower : n ≤ w
  upper : w ≤ C*n
  mass : w ≤ C*S.card^3
  inside : ∀ b ∈ S, b ∈ A ∧ x ≤ b ∧ b < x+w
  large : ∀ b ∈ S, w ≤ b
  gap : 0 < d
  sep : ∀ b ∈ S, ∀ c ∈ S, b < c → b+d ≤ c
  fill : p*w ≤ q*d*S.card

/-- Arbitrarily long multiplicative ranges of scales have separated pieces,
with one fixed size constant for all the ranges. -/
def RecurrentPieces (A : Set ℕ) (p q : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∃ H : ℕ, L ≤ H ∧
    ∀ n : ℕ, H ≤ n → n ≤ L*H → ∃ S x w d, SpacedPiece A C p q n S x w d

variable {A : Set ℕ} {C p q n x w d k h : ℕ} {S : Finset ℕ}

private theorem SpacedPiece.span (B : SpacedPiece A C p q n S x w d) :
    d*S.card ≤ w+d := by
  let f (b : ℕ) := (b-x)/d
  have cell (b : ℕ) (hb : b ∈ S) :
      x+d*f b ≤ b ∧ b < x+d*f b+d := by
    have := (B.inside b hb).2.1
    have h1 : d*f b+(b-x)%d = b-x := Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (b-x) B.gap
    omega
  have small : S.card ≤ (range (w/d+1)).card := by
    apply card_le_card_of_injOn f
    · intro b hb
      have := (B.inside b hb).2.2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : b-x ≤ w)))
    intro b hb c hc he
    have h1 := cell b hb
    have h2 := cell c hc
    rw [he] at h1
    have := B.sep b hb c hc
    have := B.sep c hc b hb
    omega
  rw [card_range] at small
  refine (Nat.mul_le_mul_left d small).trans ?_
  rw [Nat.mul_add, Nat.mul_one, mul_comm d (w/d)]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

private theorem RecurrentPieces.bound (hr : RecurrentPieces A p q) : p ≤ 2*q := by
  obtain ⟨C,_,hr⟩ := hr
  obtain ⟨H,hH,hS⟩ := hr (C+1) (by omega)
  obtain ⟨S,x,w,d,B⟩ := hS H le_rfl (Nat.le_mul_of_pos_left _ (by omega))
  have hw := B.lower
  have hm : 2 ≤ S.card := by
    by_contra! hlt
    have h1 := B.mass.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (show S.card ≤ 1 by omega) 3))
    norm_num at h1
    omega
  have hdw : d ≤ w := by
    have hs := B.span
    have := Nat.mul_le_mul_left d hm
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w by omega)
  have h2 : d*S.card ≤ 2*w := by have := B.span; omega
  linarith only [B.fill, Nat.mul_le_mul_left q h2]

private theorem SpacedPiece.thicken (B : SpacedPiece A C p q n S x w d)
    {F : ℕ} (hp : 4 ≤ p) (hC : 1 ≤ C) (hF : 1 ≤ F) (hh : 0 < h)
    (hl : h ≤ w) (hu : w ≤ F*h) (hbad : ¬ ThinAt S w h) :
    ∃ U y w' d', SpacedPiece A (C*F^3) (p+1) q h U y w' d' := by
  unfold ThinAt at hbad
  push Not at hbad
  obtain ⟨U,hU,y,hy,ht⟩ := hbad
  have more : h*S.card ≤ w*U.card := by linarith only [ht, Nat.zero_le (h*S.card)]
  have hs : S.card ≤ F*U.card := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith only [more, Nat.mul_le_mul_right U.card hu]
  have mass : h ≤ C*F^3*U.card^3 := by
    calc
      _ ≤ C*S.card^3 := hl.trans B.mass
      _ ≤ C*(F*U.card)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3)
      _ = _ := by ring
  have fill : (p+1)*h ≤ q*d*U.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*w by omega)
    have step : 4*(p+1) ≤ 5*p := by omega
    linarith only [Nat.mul_le_mul_right (h*w) step, Nat.mul_le_mul_left (5*h) B.fill,
      Nat.mul_le_mul_left (q*d) ht.le]
  refine ⟨U,y,h,d,le_rfl,Nat.le_mul_of_pos_left _ (by positivity),mass,?_,?_,B.gap,?_,fill⟩
  · exact fun b hb ↦ ⟨(B.inside b (hU hb)).1,hy b hb⟩
  · exact fun b hb ↦ hl.trans (B.large b (hU hb))
  · exact fun b hb c hc ↦ B.sep b (hU hb) c (hU hc)

private def jump (k : ℕ) := (20*k)^3

private theorem jump_pos (hk : 1 ≤ k) : 1 ≤ jump k := by
  unfold jump
  exact Nat.one_le_pow _ _ (by omega)

/-- A lower bound at v and the elementary upper bound at u supply enough
distinct labels in (u,v]. -/
private theorem tag_count [DecidablePred (· ∈ A)] (hA : NtupleCondition A 3)
    (hk : 1 ≤ k) (hg : ∀ N, N ≤ (k*(tally A N+1))^3)
    {u v : ℕ} (hu : 0 < u) (hv : v = jump k*u) :
    v ≤ (2*k*((Ioc u v).filter (· ∈ A)).card)^3 := by
  have huv : u ≤ v := hv.symm ▸ Nat.le_mul_of_pos_left u (jump_pos hk)
  have hc : (tally A u+1)^3 ≤ 648*u := by
    rcases Nat.eq_zero_or_pos (tally A u) with h0 | h0
    · rw [h0]; norm_num; omega
    calc
      _ ≤ (2*tally A u)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*(tally A u)^3 := by ring
      _ ≤ 648*u := by linarith only [count_cube hA u]
  have hd : (k*(2*(tally A u+1)))^3 ≤ v := by
    rw [hv, jump]
    linarith only [Nat.mul_le_mul_left (8*k^3) hc, Nat.zero_le (k^3*u)]
  have hd' := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hd.trans (hg v))
  have h2 := Nat.le_of_mul_le_mul_left hd' hk
  refine (hg v).trans (Nat.pow_le_pow_left ?_ 3)
  rw [mul_comm 2 k, mul_assoc]
  apply Nat.mul_le_mul_left
  have := tally_split A huv
  omega

private theorem piece_cost {R : ℕ} {T : Finset ℕ}
    (hS : ∀ b ∈ S, b ∈ A ∧ x ≤ b ∧ b < x+w)
    (hh : 0 < h) (hw : 16*h ≤ w) (hT : ∀ a ∈ T, 8*a ≤ w)
    (hm : w ≤ R*S.card^3) (hm' : w ≤ R*T.card^3) (ht : ThinAt S w h) :
    h ≤ 3*R*∑ z ∈ T ×ˢ S, window A (z.1+z.2) (2*h) := by
  have lower : w ≤ R*(T.card*S.card^2) := by
    rcases le_total T.card S.card with hle | hle
    · refine hm'.trans ?_
      rw [pow_succ' T.card 2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
    · refine hm.trans ?_
      rw [pow_succ' S.card 2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
  have hs := sum_le_sum (fun a ha ↦ bin_overlap hS hh hw (hT a ha) ht)
  rw [sum_const, smul_eq_mul, ← mul_sum] at hs
  rw [sum_product]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
  linarith only [Nat.mul_le_mul_left R hs, Nat.mul_le_mul_left h lower]

private theorem few_rows (hA : NtupleCondition A 3) (hh : 0 < h) {M R : ℕ}
    (P : ℕ → Finset (ℕ × ℕ)) (hd : ((range M) : Set ℕ).PairwiseDisjoint P)
    (valid : ∀ i ∈ range M, ∀ z ∈ P i, z.1 ∈ A ∧ z.2 ∈ A ∧ 0 < z.1 ∧ z.1 ≤ z.2)
    (cost : ∀ i ∈ range M, h ≤ 3*R*∑ z ∈ P i, window A (z.1+z.2) (2*h)) :
    M ≤ 6*R := by
  have hb := pair_window hA (2*h) ((range M).biUnion P) (by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact valid i hi z hz)
  rw [sum_biUnion hd] at hb
  have hc := sum_le_sum cost
  rw [sum_const, smul_eq_mul, card_range, ← mul_sum] at hc
  apply Nat.le_of_mul_le_mul_right _ hh
  linarith only [hc, Nat.mul_le_mul_left (3*R) hb]

/-- Each of M scales supplies a disjoint range of labels. At least one
piece must have an overfull h-cell, or the pair budget is exceeded. -/
private theorem RecurrentPieces.step (hr : RecurrentPieces A p q) (hp : 4 ≤ p)
    (hA : NtupleCondition A 3) (hk : 1 ≤ k) (hg : ∀ N, N ≤ (k*(tally A N+1))^3) :
    RecurrentPieces A (p+1) q := by
  classical
  obtain ⟨C,hC,hr⟩ := hr
  let R := C*16*(2*k)^3
  let M := 6*R+1
  let F := C*16*jump k^M
  have hj := jump_pos hk
  have hF : 0 < F := by unfold F; positivity
  refine ⟨C*F^3,show 0 < C*F^3 by positivity,?_⟩
  intro L hL
  obtain ⟨H,hH,blocks⟩ := hr (F*L) (Nat.mul_pos hF hL)
  have hLH := (Nat.le_mul_of_pos_left L hF).trans hH
  refine ⟨H,hLH,?_⟩
  intro h hlo hhi
  have hh : 0 < h := by omega
  let u (i : ℕ) := jump k^i*h
  have mono : Monotone u := fun _ _ hij ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hj hij)
  have low (i : ℕ) : h ≤ u i := by simpa [u] using mono (Nat.zero_le i)
  have ub (i : ℕ) (hi : i ∈ range M) : C*(16*u (i+1)) ≤ F*h := by
    calc
      _ ≤ C*(16*u M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mono (mem_range.mp hi)))
      _ = F*h := by unfold F u; ring
  have pick (i : ℕ) (hi : i ∈ range M) : ∃ S x w d, SpacedPiece A C p q (16*u (i+1)) S x w d := by
    apply blocks
    · have := low (i+1); omega
    · exact (Nat.le_mul_of_pos_left _ hC).trans ((ub i hi).trans
        ((Nat.mul_le_mul_left F hhi).trans (by rw [mul_assoc F L H])))
  choose! S x w d B using pick
  by_cases bad : ∃ i ∈ range M, ¬ ThinAt (S i) (w i) h
  · obtain ⟨i,hi,hn⟩ := bad
    have := (B i hi).lower
    have := low (i+1)
    exact (B i hi).thicken hp hC hF hh (by omega) ((B i hi).upper.trans (ub i hi)) hn
  let T (i : ℕ) := (Ioc (u i) (u (i+1))).filter (· ∈ A)
  let P (i : ℕ) := T i ×ˢ S i
  have hd : ((range M) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro z hi hj'
    have h1 := mem_Ioc.mp (mem_filter.mp (mem_product.mp hi).1).1
    have h2 := mem_Ioc.mp (mem_filter.mp (mem_product.mp hj').1).1
    rcases lt_or_gt_of_ne hij with lt | gt
    · have := mono (show i+1 ≤ j by omega); omega
    · have := mono (show j+1 ≤ i by omega); omega
  have valid : ∀ i ∈ range M, ∀ z ∈ P i, z.1 ∈ A ∧ z.2 ∈ A ∧ 0 < z.1 ∧ z.1 ≤ z.2 := by
    intro i hi z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨ha,haA⟩ := mem_filter.mp ha
    have := mem_Ioc.mp ha
    have := (B i hi).lower
    have := (B i hi).large _ hb
    exact ⟨haA,((B i hi).inside _ hb).1,by omega,by omega⟩
  exfalso
  apply Nat.not_succ_le_self (6*R)
  apply few_rows hA hh P hd valid
  intro i hi
  have bl := B i hi
  have lb := bl.lower
  have ul := low (i+1)
  have thin : ThinAt (S i) (w i) h := not_not.mp fun hn ↦ bad ⟨i,hi,hn⟩
  refine piece_cost (T := T i) bl.inside hh (by omega) ?_ ?_ ?_ thin
  · intro a ha
    have := (mem_Ioc.mp (mem_filter.mp ha).1).2
    omega
  · refine bl.mass.trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.le_mul_of_pos_right C (by decide : 0 < 16)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have ct : u (i+1) ≤ (2*k*(T i).card)^3 := tag_count hA hk hg (hh.trans_le (low i))
      (by unfold u; rw [pow_succ']; ring)
    refine bl.upper.trans ((Nat.mul_le_mul_left C (Nat.mul_le_mul_left 16 ct)).trans ?_)
    unfold R
    exact le_of_eq (by ring)

/-- Recurrent separated pieces preclude positive lower density. -/
theorem liminf_zero_of_recurrent_pieces (hA : NtupleCondition A 3)
    (hr : RecurrentPieces A p q) (hp : 4 ≤ p) :
    Filter.atTop.liminf (fun N : ℕ ↦ (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1/3 : ℝ)) = 0 := by
  apply (zero_criterion hA).mpr
  intro k hk
  by_contra! hg
  have all (j : ℕ) : RecurrentPieces A (p+j) q := by
    induction j with
    | zero => exact hr
    | succ j ih => exact ih.step (by omega) hA hk hg
  have := (all (2*q+1)).bound
  omega

/-- A critical-size subset in a length n window, separated by d. -/
def Packed (A : Set ℕ) (C n d : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (x : ℕ), n ≤ (C*S.card)^3 ∧
    (∀ b ∈ S, b ∈ A ∧ x ≤ b ∧ b < x+n) ∧ (∀ b ∈ S, n ≤ b) ∧
    ∀ b ∈ S, ∀ c ∈ S, b < c → b+d ≤ c

/-- Delete the left endpoint of each close pair, then take the most
populated length n cell. This retains a fixed fraction at square-root spacing. -/
theorem square_root_packing (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k*(tally A N+1))^3) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n d : ℕ, 0 < n → (6*k)^3*d^2 ≤ n → Packed A C n d := by
  classical
  refine ⟨jump k+1,by omega,?_⟩
  intro n d hn hd
  let T := (Ioc n (jump k*n)).filter (· ∈ A)
  let P := (T ×ˢ T).filter fun z ↦ z.1 < z.2 ∧ z.2 - z.1 < d
  have hp : GapFamily A 0 d P := by
    intro z hz
    simp only [P,T,mem_filter,mem_product] at hz
    exact ⟨hz.1.1.2,hz.1.2.2,hz.2.1,Nat.zero_le _,by simpa using hz.2.2⟩
  have small := (gap_window_cube hA hp (hg d)).trans hd
  have mass : 10^3*n ≤ T.card^3 := by
    have hT : jump k*n ≤ (2*k*T.card)^3 := tag_count hA hk hg hn rfl
    unfold jump at hT
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*k)^3 by positivity)
    linarith only [hT]
  let U := T \ P.image Prod.fst
  have big : n ≤ U.card^3 := by
    have hu : T.card ≤ U.card + P.card := card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left card_image_le _)
    by_contra! hl
    have ht : T.card^3 ≤ (2*max U.card P.card)^3 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at ht
    rcases le_total U.card P.card with h|h
    · rw [max_eq_right h] at ht; omega
    · rw [max_eq_left h] at ht; omega
  let I := range (jump k+1)
  let f (b : ℕ) := b/n
  have maps (b : ℕ) (hb : b ∈ U) : f b ∈ I := by
    have := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hb).1).1).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.add_mul]; omega))
  let V (i : ℕ) := U.filter (fun b ↦ f b = i)
  obtain ⟨i,_,hi⟩ := exists_max_image I (fun j ↦ (V j).card) (by simp [I])
  have hm : U.card ≤ (jump k+1)*(V i).card := by
    have h := card_le_mul_card_image_of_maps_to maps (V i).card hi
    simpa [I,mul_comm] using h
  refine ⟨V i,i*n,big.trans (Nat.pow_le_pow_left hm 3),?_,?_,?_⟩
  · intro b hb
    obtain ⟨hu,he⟩ := mem_filter.mp hb
    have hx := Nat.div_add_mod b n
    change b/n = i at he
    rw [he,mul_comm n i] at hx
    have := Nat.mod_lt b hn
    exact ⟨(mem_filter.mp (mem_sdiff.mp hu).1).2,by omega,by omega⟩
  · exact fun b hb ↦ (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).1).1.le
  intro b hb c hc hbc
  obtain ⟨hbt,hb'⟩ := mem_sdiff.mp (mem_filter.mp hb).1
  have hct := (mem_sdiff.mp (mem_filter.mp hc).1).1
  by_contra! hlt
  exact hb' (mem_image.mpr ⟨(b,c),mem_filter.mpr ⟨mem_product.mpr ⟨hbt,hct⟩,hbc,by dsimp; omega⟩,rfl⟩)

/-- At critical spacing the corresponding packing must fail somewhere in
every sufficiently long multiplicative range, for each fixed constant. -/
theorem critical_packing_failure (hA : NtupleCondition A 3) (hk : 1 ≤ k)
    (hg : ∀ N, N ≤ (k*(tally A N+1))^3) (hC : 1 ≤ C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ H : ℕ, L ≤ H → ∃ n : ℕ, H ≤ n ∧ n ≤ L*H ∧
      ∀ d : ℕ, n^2 ≤ (C*d)^3 → ¬ Packed A C n d := by
  by_contra! hh
  have hr : RecurrentPieces A 4 (4*C^2) := by
    refine ⟨C^3,Nat.one_le_pow _ _ hC,?_⟩
    intro L hL
    obtain ⟨H,hH,h⟩ := hh L hL
    refine ⟨H,hH,?_⟩
    intro n hn hn'
    obtain ⟨d,hd,S,x,hm,hi,hl,hs⟩ := h n hn hn'
    have hn0 : 0 < n := by omega
    have hd0 : 0 < d := by
      by_contra! hz
      simp [show d = 0 by omega, hn0.ne'] at hd
    have hf : n ≤ C^2*d*S.card := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      calc
        n^3 = n^2*n := by ring
        _ ≤ (C*d)^3*(C*S.card)^3 := Nat.mul_le_mul hd hm
        _ = _ := by ring
    rw [mul_pow] at hm
    exact ⟨S,x,n,d,le_rfl,Nat.le_mul_of_pos_left _ (by positivity),hm,hi,hl,hd0,hs,
      by linarith only [hf]⟩
  obtain ⟨N,hN⟩ := (zero_criterion hA).mp (liminf_zero_of_recurrent_pieces hA hr (by decide)) k hk
  exact (hg N).not_gt hN

#print axioms square_root_packing
#print axioms critical_packing_failure
#print axioms liminf_zero_of_recurrent_pieces
end Erdos41
