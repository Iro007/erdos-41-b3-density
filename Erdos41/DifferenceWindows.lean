module

public import Erdos41.Windows

/-! Bounds for short intervals of positive differences. The endpoints
of the pairs need not lie below the length of the interval. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-- Pairs of elements of A with positive difference in [x,x+H). -/
def GapFamily (A : Set ℕ) (x H : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ x ≤ p.2 - p.1 ∧ p.2 - p.1 < x + H

variable {A : Set ℕ} {P : Finset (ℕ × ℕ)} {x H : ℕ}

private theorem triple_entry (hA : NtupleCondition A 3) {a b c d e f : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hs : a+b+c = d+e+f) : a = d ∨ a = e ∨ a = f := by
  have hm : ({a,b,c} : Multiset ℕ) = {d,e,f} := by
    apply hA
    · simpa using And.intro ha (And.intro hb hc)
    · simpa using And.intro hd (And.intro he hf)
    · simp
    · simp
    · simpa [add_assoc] using hs
  have ht : a ∈ ({d,e,f} : Multiset ℕ) := hm ▸ (by simp : a ∈ ({a,b,c} : Multiset ℕ))
  simpa using ht

theorem GapFamily.card_le (hP : GapFamily A x H P) (hA : NtupleCondition A 3) :
    P.card ≤ H := by
  rw [← card_range H]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.2 - p.1 - x)
  · intro p hp
    obtain ⟨_,_,_,hl,hu⟩ := hP p hp
    change p.2 - p.1 - x ∈ range H
    rw [mem_range]
    omega
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  obtain ⟨ha,hb,hab,hl,_⟩ := hP _ hp
  obtain ⟨hc,hd,hcd,hl',_⟩ := hP _ hq
  dsimp at ha hb hc hd hab hcd hl hl' he
  have := triple_entry hA ha hd hb hc hb hb (by omega)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Label a gap b-a by t in T, omitting t=a. The output b-a+t and
one order bit recover the gap and the label. R can be any set of outputs. -/
theorem gap_output_budget (hA : NtupleCondition A 3) (hP : GapFamily A x H P)
    (T R : Finset ℕ) (hT : ∀ t ∈ T, t ∈ A)
    (hR : ∀ p ∈ P, ∀ t ∈ T, t ≠ p.1 → p.2 - p.1 + t ∈ R) :
    P.card * (T.card - 1) ≤ 2 * R.card := by
  let F (p : ℕ × ℕ) := T.erase p.1
  have lower : P.card * (T.card - 1) ≤ (P.sigma F).card := by
    rw [card_sigma]
    calc
      _ = ∑ _ ∈ P, (T.card - 1) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p _ ↦ ?_
        dsimp [F]
        by_cases ha : p.1 ∈ T
        · exact (card_erase_of_mem ha).ge
        · rw [erase_eq_of_notMem ha]; omega
  let f : (Σ _ : ℕ × ℕ, ℕ) → ℕ × Bool := fun q ↦
    (q.1.2 - q.1.1 + q.2, decide (q.1.2 ≤ q.2))
  let target : Finset (ℕ × Bool) := R ×ˢ univ
  have maps : Set.MapsTo f (P.sigma F) target := by
    rintro ⟨p,t⟩ hp
    obtain ⟨hp,ht⟩ := mem_sigma.mp hp
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    change f ⟨p,t⟩ ∈ target
    rw [show target = R ×ˢ (univ : Finset Bool) from rfl, mem_product]
    exact ⟨hR p hp t ht hne,mem_univ _⟩
  have inj : Set.InjOn f (P.sigma F) := by
    rintro ⟨⟨a,b⟩,t⟩ h ⟨⟨c,d⟩,s⟩ h' he
    obtain ⟨hp,ht⟩ := mem_sigma.mp h
    obtain ⟨hq,hs⟩ := mem_sigma.mp h'
    obtain ⟨ha,hb,hab,_,_⟩ := hP _ hp
    obtain ⟨hc,hd,hcd,_,_⟩ := hP _ hq
    obtain ⟨hta,ht⟩ := mem_erase.mp ht
    obtain ⟨hsc,hs⟩ := mem_erase.mp hs
    dsimp at ha hb hc hd hab hcd hta hsc
    have heq := congrArg Prod.fst he
    have hord := congrArg Prod.snd he
    dsimp [f] at heq hord
    have hcmp : b ≤ t ↔ d ≤ s := by simpa using hord
    have h1 := triple_entry hA ha hd (hT s hs) hc hb (hT t ht) (by omega)
    have h2 := triple_entry hA hb (hT t ht) hc hd (hT s hs) ha (by omega)
    have hac : a = c := by omega
    have hbd : b = d := by omega
    have hts : t = s := by omega
    subst c d s
    rfl
  refine lower.trans ((card_le_card_of_injOn f maps inj).trans ?_)
  simp [target, card_product, mul_comm]

/-- A single shifted gap window, with all small elements as labels. -/
theorem gap_window (hA : NtupleCondition A 3) (hP : GapFamily A x H P) :
    P.card * (tally A H + 1) ≤ 6 * H := by
  classical
  let T := (Icc 1 H).filter (· ∈ A)
  have h := gap_output_budget hA hP T (Ico x (x+2*H))
    (fun _ ht ↦ (mem_filter.mp ht).2) (by
      intro p hp t ht _
      obtain ⟨_,_,_,hl,hu⟩ := hP p hp
      have := (mem_Icc.mp (mem_filter.mp ht).1).2
      exact mem_Ico.mpr (by omega))
  have hT : T.card = tally A H := (tally_eq_card A H).symm
  rw [hT,Nat.card_Ico] at h
  have h1 := Nat.mul_le_mul_left P.card (show tally A H + 1 ≤ tally A H - 1 + 2 by omega)
  rw [Nat.mul_add P.card (tally A H - 1) 2] at h1
  have := hP.card_le hA
  omega

/-- The bound holds uniformly in the location of the gap window. -/
theorem gap_window_cube (hA : NtupleCondition A 3) (hP : GapFamily A x H P)
    {k : ℕ} (hg : H ≤ (k * (tally A H + 1)) ^ 3) :
    P.card ^ 3 ≤ (6 * k) ^ 3 * H ^ 2 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · have := hP.card_le hA
    simp [show P.card = 0 by omega]
  apply Nat.le_of_mul_le_mul_right _ hH
  calc
    P.card ^ 3 * H ≤ P.card ^ 3 * (k * (tally A H + 1)) ^ 3 := Nat.mul_le_mul_left _ hg
    _ = (k * (P.card * (tally A H + 1))) ^ 3 := by ring
    _ ≤ (k * (6 * H)) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left k (gap_window hA hP)) 3
    _ = ((6 * k) ^ 3 * H ^ 2) * H := by ring

/-- Erdos 41 for sets with unbounded concentration of differences at
exponent 2/3. This hypothesis is not asserted for all B3 sets. -/
theorem liminf_zero_of_gap_concentration (hA : NtupleCondition A 3)
    (hgap : ∀ C : ℕ, ∃ x H : ℕ, ∃ P : Finset (ℕ × ℕ),
      GapFamily A x H P ∧ C ^ 3 * H ^ 2 < P.card ^ 3) :
    Filter.atTop.liminf (fun N : ℕ ↦ (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1/3 : ℝ)) = 0 := by
  apply (zero_criterion hA).mpr
  intro k _
  obtain ⟨x,H,P,hP,ht⟩ := hgap (6*k)
  exact ⟨H,lt_of_not_ge (fun h ↦ ht.not_ge (gap_window_cube hA hP h))⟩

#print axioms gap_output_budget
#print axioms gap_window_cube
#print axioms liminf_zero_of_gap_concentration
end Erdos41
