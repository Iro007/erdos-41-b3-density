module

public import Erdos41.Neighbors
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

/-! An elementary container bound. Record two seeds and then either a
chosen high-degree vertex or the fact that none is present. -/

@[expose] public section
namespace Erdos41
open Finset

variable {r X m D q : ℕ} {T U V : Finset ℕ} {F : Finset (Finset ℕ)}

private theorem small_pool (hD : 0 < D) (hV : V.card ≤ D*r)
    (hF : ∀ A ∈ F, A ⊆ V ∧ A.card ≤ m) :
    F.card ≤ 4^r * D^m := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0:ℝ) < D := by positivity
  have hs : F ⊆ V.powerset := fun A ha ↦ mem_powerset.mpr (hF A ha).1
  have hb : (1 + 1/(D:ℝ))^D ≤ 4 := by
    refine (Real.one_add_div_pow_le_exp (by linarith)).trans ?_
    linarith [Real.exp_one_lt_three]
  have hw : (F.card:ℝ) * (1/(D:ℝ))^m ≤ 4^r := by
    calc
      _ = ∑ _ ∈ F, (1/(D:ℝ))^m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ F, ∏ _ ∈ A, (1/(D:ℝ)) := by
        refine sum_le_sum fun A ha ↦ ?_
        rw [prod_const]
        exact pow_le_pow_of_le_one (by positivity) (one_div_le_one_div_of_le (by norm_num)
          hd |>.trans (by norm_num)) (hF A ha).2
      _ ≤ ∑ A ∈ V.powerset, ∏ _ ∈ A, (1/(D:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hs (by intros; rw [prod_const]; positivity)
      _ = (1 + 1/(D:ℝ))^V.card := by rw [← prod_one_add, prod_const]
      _ ≤ (1 + 1/(D:ℝ))^(D*r) := pow_le_pow_right₀ (by simp) hV
      _ ≤ 4^r := by rw [pow_mul]; gcongr
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hw
  exact_mod_cast hw

/-- The remaining points must have disjoint translates. -/
def Pack (T U A : Finset ℕ) : Prop :=
  ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Disjoint (translates T U v) (translates T U w)

private theorem shrink (h : Seeds T U r X) (hr : 0 < r) (hV : V ⊆ range X)
    (hsize : 6*X ≤ V.card*r^2) (hq : 24*X ≤ q*r^3)
    (hF : ∀ A ∈ F, A ⊆ V ∧ A.card ≤ m ∧ Pack T U A) :
    ∃ code : Finset ℕ → ℕ, (∀ A ∈ F, code A ∈ range (X+1)) ∧
      ∀ i ∈ range (X+1), ∃ W ⊆ V, (q+1)*W.card ≤ q*V.card ∧
        ∀ A ∈ F, code A = i →
          (A.erase i ⊆ W ∧ (i = X ∨ i ∈ A)) := by
  classical
  let H := hot T U V q
  have get (A : Finset ℕ) : ∃ i : ℕ, (i = X ∧ Disjoint A H) ∨ (i ∈ A ∧ i ∈ H) := by
    by_cases hd : Disjoint A H
    · exact ⟨X, Or.inl ⟨rfl, hd⟩⟩
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
    exact ⟨x, Or.inr ⟨hx,hx'⟩⟩
  choose code hc using get
  have below {i : ℕ} (hi : i ∈ H) : i < X := mem_range.mp (hV (mem_filter.mp hi).1)
  refine ⟨code, ?_, ?_⟩
  · intro A _
    rcases hc A with ⟨he,_⟩ | ⟨_,hi⟩
    · simp [he]
    · exact mem_range.mpr (Nat.lt_succ_of_lt (below hi))
  intro i _
  have aux {B : Finset ℕ} (hb : B ⊆ V) (hl : V.card ≤ q*B.card) :
      (q+1)*(V \ B).card ≤ q*V.card := by
    have eq := card_sdiff_add_card_eq_card hb
    linarith only [eq, hl, congrArg (q * ·) eq, Nat.zero_le B.card]
  by_cases hi : i ∈ H
  · refine ⟨V \ nbr T U V i, sdiff_subset, aux (filter_subset ..) (mem_filter.mp hi).2, ?_⟩
    intro A ha eq
    have hm : i ∈ A := by
      have := hc A
      rw [eq] at this
      exact (this.resolve_left (fun hn ↦ (below hi).ne hn.1)).1
    refine ⟨?_, Or.inr hm⟩
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    refine mem_sdiff.mpr ⟨(hF A ha).1 hw, fun hn ↦ ?_⟩
    exact (mem_filter.mp hn).2 ((hF A ha).2.2 _ hm _ hw hne.symm)
  refine ⟨V \ H, sdiff_subset, aux (filter_subset ..) (h.many_hot hr hV hsize hq), ?_⟩
  intro A ha eq
  have := hc A
  rw [eq] at this
  obtain ⟨he,hd⟩ := this.resolve_right (fun hn ↦ hi hn.2)
  exact ⟨fun _ hw ↦ mem_sdiff.mpr ⟨(hF A ha).1 (mem_erase.mp hw).2,
    disjoint_left.mp hd (mem_erase.mp hw).2⟩, Or.inl he⟩

private theorem count_pack (h : Seeds T U r X) (hr : 0 < r) (hD : 0 < D)
    (hq : 24*X ≤ q*r^3) (hd : 6*X ≤ D*r^3)
    (j : ℕ) (hV : V ⊆ range X) (hj : V.card * q^j ≤ D*r*(q+1)^j)
    (hF : ∀ A ∈ F, A ⊆ V ∧ A.card ≤ m ∧ Pack T U A) :
    F.card ≤ 4^r * D^m * (X+1)^j := by
  induction j generalizing V F with
  | zero =>
    simp only [pow_zero, mul_one] at hj ⊢
    exact small_pool hD hj (fun A ha ↦ ⟨(hF A ha).1, (hF A ha).2.1⟩)
  | succ j ih =>
    by_cases hm : V.card ≤ D*r
    · have h1 := small_pool hD hm (F := F) (m := m)
        (fun A ha ↦ ⟨(hF A ha).1, (hF A ha).2.1⟩)
      exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hsize : 6*X ≤ V.card*r^2 := by
      calc
        _ ≤ D*r^3 := hd
        _ = D*r*r^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_ge hm)
    obtain ⟨code,hc,hs⟩ := shrink h hr hV hsize hq hF
    rw [pow_succ, ← mul_assoc]
    refine le_trans (card_le_mul_card_image_of_maps_to hc (4^r * D^m * (X+1)^j) ?_) (by rw [card_range])
    intro i hi
    obtain ⟨W,hWV,hw,hsub⟩ := hs i hi
    have hsmall : W.card*q^j ≤ D*r*(q+1)^j := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
      rw [pow_succ, pow_succ] at hj
      linarith only [hj, Nat.mul_le_mul_right (q^j) hw]
    let G := F.filter fun A ↦ code A = i
    have erase_code {A : Finset ℕ} (ha : A ∈ G) :
        A.erase i ⊆ W ∧ (i = X ∨ i ∈ A) :=
      hsub A (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have hsubG {A : Finset ℕ} (ha : A ∈ G) : A ⊆ V ∧ A.card ≤ m ∧ Pack T U A :=
      hF A (mem_filter.mp ha).1
    have hinj : Set.InjOn (fun A : Finset ℕ ↦ A.erase i) G := by
      intro A ha B hb he
      change A.erase i = B.erase i at he
      by_cases hix : i = X
      · have hn {S} (hs : S ∈ G) : i ∉ S := fun hi' ↦
          (mem_range.mp (hV ((hsubG hs).1 hi'))).ne hix
        rwa [erase_eq_of_notMem (hn ha), erase_eq_of_notMem (hn hb)] at he
      have hm {S} (hs : S ∈ G) : i ∈ S := (erase_code hs).2.resolve_left hix
      exact (insert_erase (hm ha)).symm.trans
        ((congrArg (insert i) he).trans (insert_erase (hm hb)))
    change G.card ≤ _
    rw [← card_image_iff.mpr hinj]
    refine ih (hWV.trans hV) hsmall ?_
    intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    refine ⟨(erase_code hs).1, card_erase_le.trans (hsubG hs).2.1, ?_⟩
    exact fun v hv w hw ↦ (hsubG hs).2.2 v (mem_erase.mp hv).2 w (mem_erase.mp hw).2

private theorem choose_seeds {A : Finset ℕ} (h : Clean A) (hA : A ⊆ range X)
    (hs : 2*r ≤ A.card) :
    ∃ p : Finset ℕ × Finset ℕ, Seeds p.1 p.2 r X ∧ p.1 ∪ p.2 ⊆ A := by
  obtain ⟨T,ht,hct⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  have ht' : r ≤ (A \ T).card := by rw [card_sdiff_of_subset ht]; omega
  obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq ht'
  have hsub : T ∪ U ⊆ A := union_subset ht (hu.trans sdiff_subset)
  exact ⟨(T,U), ⟨hct,hcu,hsub.trans hA,Disjoint.mono_right hu disjoint_sdiff,
    h.subset hsub⟩, hsub⟩

/-- Count any family of m-element sets in [0,X) with unique triple sums. -/
theorem count_clean (hr : 0 < r) (hD : 0 < D) (hq : 24*X ≤ D*r^3)
    (hm : 2*r ≤ m) (hstart : X * D^r ≤ D*r*(D+1)^r)
    (hF : ∀ A ∈ F, A ⊆ range X ∧ A.card = m ∧ Clean A) :
    F.card ≤ 4^r * D^m * (X+1)^(3*r) := by
  classical
  have choose (A : Finset ℕ) (ha : A ∈ F) :
      ∃ p : Finset ℕ × Finset ℕ, Seeds p.1 p.2 r X ∧ p.1 ∪ p.2 ⊆ A := by
    obtain ⟨hs,hc,h⟩ := hF A ha
    exact choose_seeds h hs (hm.trans hc.ge)
  choose! pick hp using choose
  let all := powersetCard r (range X)
  have maps (A : Finset ℕ) (ha : A ∈ F) : pick A ∈ all ×ˢ all := by
    have h := (hp A ha).1
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left.trans h.small,h.sizeT⟩,
      mem_powersetCard.mpr ⟨subset_union_right.trans h.small,h.sizeU⟩⟩
  have tall : all.card ≤ (X+1)^r := by
    unfold all
    rw [card_powersetCard, card_range]
    exact (Nat.choose_le_pow X r).trans (Nat.pow_le_pow_left (Nat.le_succ X) r)
  refine le_trans (card_le_mul_card_image_of_maps_to maps (4^r * D^m * (X+1)^r) ?_) ?_
  · rintro ⟨T,U⟩ _
    let G := F.filter fun A ↦ pick A = (T,U)
    have info {A} (ha : A ∈ G) : Seeds T U r X ∧ T ∪ U ⊆ A := by
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      simpa only [he] using hp A ha
    change G.card ≤ _
    rcases G.eq_empty_or_nonempty with he | ⟨A,ha⟩
    · simp [he]
    have hinj : Set.InjOn (fun S : Finset ℕ ↦ S \ (T ∪ U)) G := by
      intro S hs B hb heq
      exact (sdiff_union_of_subset (info hs).2).symm.trans
        ((congrArg (· ∪ (T ∪ U)) heq).trans (sdiff_union_of_subset (info hb).2))
    rw [← card_image_iff.mpr hinj]
    refine count_pack (info ha).1 hr hD hq (by omega) r (V := range X)
      (Subset.refl _) (by rwa [card_range]) ?_
    intro S hs
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨hB,hc,hc'⟩ := hF B (mem_filter.mp hb).1
    have hsub := (info hb).2
    refine ⟨sdiff_subset.trans hB,(card_le_card sdiff_subset).trans hc.le,?_⟩
    exact fun _ hv _ hw hne ↦ hc'.disjoint_shifts (subset_union_left.trans hsub)
      (subset_union_right.trans hsub) hv hw hne
  · rw [card_product, show 3*r = r+(r+r) by omega, pow_add, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul tall tall))

#print axioms count_clean
end Erdos41
