module

public import Erdos41.Digits

/-! Deterministic simultaneous control of energy and a family of prescribed
offsets. A surviving pattern gets eight times its score at an active node. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

variable {α : Type} (F : Finset α) (parents : α → Finset ℕ) (want : α → ℕ → Offset)

def ticket (P : Finset ℕ) (w : ℕ → Offset) (i : ℕ) (j : Offset) : ℝ :=
  if i ∈ P then (if j = w i then 8 else 0) else 1

theorem ticket_nonneg (P : Finset ℕ) (w : ℕ → Offset) (i : ℕ) (j : Offset) :
    0 ≤ ticket P w i j := by unfold ticket; split_ifs <;> norm_num

private theorem ticket_mean (P : Finset ℕ) (w : ℕ → Offset) (i : ℕ) :
    ∑ j : Offset, ticket P w i j = 8 := by
  by_cases h : i ∈ P <;> simp [ticket, h, Offset]

def score (s : Finset ℕ) (z : ℕ → Offset) : ℝ :=
  ∑ A ∈ F, ∏ i ∈ s, ticket (parents A) (want A) i (z i)

private theorem score_nonneg (s : Finset ℕ) (z : ℕ → Offset) :
    0 ≤ score F parents want s z :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ ticket_nonneg ..

private theorem score_mean (s : Finset ℕ) (z : ℕ → Offset) {i : ℕ} (hi : i ∉ s) :
    ∑ j : Offset, score F parents want (insert i s) (Function.update z i j) =
    8 * score F parents want s z := by
  unfold score
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← ticket_mean (parents A) (want A) i, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [prod_insert hi, Function.update_self]
  congr 1
  refine prod_congr rfl fun p hp ↦ ?_
  rw [Function.update_of_ne (show p ≠ i by rintro rfl; contradiction)]

private theorem joint_step (s : Finset ℕ) (z : ℕ → Offset) {i : ℕ} (hi : i ∉ s)
    (v : Offset → Weight) (hz : ∑ j, v j = 0) (f : Weight) (c : ℝ) :
    ∃ j, 2*firstOrder f (v j) + c*score F parents want (insert i s) (Function.update z i j)
      ≤ c*score F parents want s z := by
  have he : ∑ j : Offset, (2*firstOrder f (v j) +
        c*score F parents want (insert i s) (Function.update z i j)) =
      ∑ _ : Offset, c*score F parents want s z := by
    rw [sum_add_distrib, ← mul_sum, firstOrder_sum _ _ _ hz, ← mul_sum,
      score_mean F parents want s z hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty he.le
  exact ⟨j,hj⟩

/-- A linear budget pays for the worst quadratic and higher-order terms.
Only the first variation and the change of score have to balance. -/
private theorem potential (v : ℕ → Offset → Weight) (hz : ∀ i, ∑ j, v i j = 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ i j, energy (v i j) ≤ B)
    {L : ℝ} (hl : 1 ≤ L) {c : ℝ} (hc : 0 ≤ c) (hi : c*F.card ≤ 32*L^2*B)
    (s : Finset ℕ) (hs : s.card ≤ L) :
    ∃ z : ℕ → Offset,
      energy (∑ p ∈ s, v p (z p)) + c*score F parents want s z ≤
        32*L^2*B + 99*L*B*s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, ?_⟩
    simpa [score, energy, mass₂, corr] using hi
  | @insert i s hi' ih =>
    rw [card_insert_of_notMem hi', Nat.cast_add, Nat.cast_one] at hs
    obtain ⟨z,hz'⟩ := ih (by linarith)
    let f := ∑ p ∈ s, v p (z p)
    change energy f + _ ≤ _ at hz'
    have h₀ := mul_nonneg hc (score_nonneg F parents want s z)
    have hL : 0 < L := by linarith
    have bound : energy f ≤ 144 * L^2*B := by
      have h1 := mul_le_mul_of_nonneg_left (show (s.card:ℝ) ≤ L by linarith)
        (show 0 ≤ L*B by positivity)
      linarith only [h₀, hz', h1, show 0 ≤ L^2*B by positivity]
    obtain ⟨j,hj⟩ := joint_step F parents want s z hi' (v i) (hz i) f c
    have hm : mass₂ (f * v i j) ≤ 12*L*B := by
      apply le_of_sq_le_sq _ (by positivity)
      exact (mass₂_mul_sq f (v i j)).trans ((mul_le_mul bound (hb i j)
        (energy_nonneg _) (by positivity)).trans_eq (by ring))
    refine ⟨Function.update z i j, ?_⟩
    have he : ∑ p ∈ s, v p (Function.update z i j p) = f := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [Function.update_of_ne (show p ≠ i by rintro rfl; contradiction)]
    rw [sum_insert hi', Function.update_self, he, add_comm (v i j),
      card_insert_of_notMem hi', Nat.cast_add, Nat.cast_one]
    linarith only [energy_variation f (v i j), hj, hm, hb i j, hz',
      mul_le_mul_of_nonneg_right hl hB.le]

theorem choose_guarded (s : Finset ℕ) (hs : 0 < s.card)
    (v : ℕ → Offset → Weight) (hz : ∀ i, ∑ j, v i j = 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ i j, energy (v i j) ≤ B) :
    ∃ z : ℕ → Offset, energy (∑ p ∈ s, v p (z p)) ≤ 144 * (s.card:ℝ)^2 * B ∧
      score F parents want s z ≤ 8*F.card := by
  rcases F.eq_empty_or_nonempty with rfl | h
  · obtain ⟨z,hz'⟩ := choose_increments s v hz hB.le hb
    exact ⟨z, hz'.trans (by gcongr; norm_num), by simp [score]⟩
  have hl : (1:ℝ) ≤ s.card := by exact_mod_cast hs
  have hN : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr h
  let c : ℝ := 32*(s.card:ℝ)^2*B/F.card
  have hc : 0 < c := by unfold c; positivity
  have he : c*F.card = 32*(s.card:ℝ)^2*B := div_mul_cancel₀ _ hN.ne'
  obtain ⟨z,hz'⟩ := potential F parents want v hz hB hb hl hc.le he.le s le_rfl
  refine ⟨z, ?_, ?_⟩
  · linarith only [hz', mul_nonneg hc.le (score_nonneg F parents want s z),
      show 0 ≤ (s.card:ℝ)^2 * B by positivity]
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hz', he, energy_nonneg (∑ p ∈ s, v p (z p)),
      show 0 ≤ (s.card:ℝ)^2 * B by positivity]

#print axioms choose_guarded
end Erdos41
