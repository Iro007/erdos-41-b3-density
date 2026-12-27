module

public import Erdos41.Choice

/-! One prefix is replaced by one residue class modulo eight of the next digits. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

-- Keep the kernel from evaluating the ranges of millions of digits during
-- unification. The two projection lemmas expose the concrete values.
opaque base : {q : ℕ // q = 16777216} := ⟨16777216, rfl⟩
opaque width : {r : ℕ // r = 2097152} := ⟨2097152, rfl⟩
def Q : ℕ := base.val
def R : ℕ := width.val
theorem Q_def : Q = 16777216 := base.property
theorem R_def : R = 2097152 := width.property
def P : ℕ := 256
abbrev Offset := Fin 8

theorem Q_pos : 0 < Q := by rw [Q_def]; decide
theorem R_pos : 0 < R := by rw [R_def]; decide
theorem P_pos : 0 < P := by decide

def child (p : ℕ) (z : Offset) (j : ℕ) := Q*p + (8*j + z.val)

def kids (p : ℕ) (z : Offset) : Finset ℕ := (range R).image (child p z)

def next (S : Finset ℕ) (z : ℕ → Offset) := S.biUnion fun p ↦ kids p (z p)

theorem child_inj (p : ℕ) (z : Offset) : Function.Injective (child p z) := by
  intro x y h
  unfold child at h
  omega

theorem kids_card (p : ℕ) (z : Offset) : (kids p z).card = R := by
  rw [kids, card_image_of_injective _ (child_inj _ _), card_range]

theorem kids_range {p x : ℕ} {z : Offset} (h : x ∈ kids p z) :
    Q*p ≤ x ∧ x < Q*p + Q := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  have hj := mem_range.mp hi
  unfold child
  rw [Q_def]
  rw [R_def] at hj
  omega

theorem kids_disjoint (S : Finset ℕ) (z : ℕ → Offset) :
    (S : Set ℕ).PairwiseDisjoint (fun p ↦ kids p (z p)) := by
  intro p _ q _ hpq
  refine disjoint_left.mpr fun i hip hiq ↦ ?_
  have h := kids_range hip
  have h' := kids_range hiq
  rw [Q_def] at h h'
  omega

theorem next_card (S : Finset ℕ) (z : ℕ → Offset) :
    (next S z).card = S.card * R := by
  rw [next, card_biUnion (kids_disjoint S z)]
  simp [kids_card]

/-- A prefix p with L possible completions has total mass W. -/
def block (p L : ℕ) (W : ℝ) : Weight :=
  ∑ i ∈ range L, single (↑(L*p + i) : ℤ) (W/L)

def profile (S : Finset ℕ) (L : ℕ) (W : ℝ) : Weight :=
  ∑ p ∈ S, block p L W

private theorem chunk (f : ℕ → Weight) (a b : ℕ) :
    (∑ i ∈ range (a*b), f i) = ∑ j ∈ range a, ∑ i ∈ range b, f (b*j + i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm b a]

theorem block_split (p L : ℕ) (W : ℝ) :
    block p (Q*L) W = ∑ j ∈ range Q, block (Q*p+j) L (W/Q) := by
  unfold block
  rw [chunk]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, div_div, show Q*L*p + (L*j+i) = L*(Q*p+j)+i by ring]

theorem block_cost (p L : ℕ) (W : ℝ) (hL : 0 < L) (hW : 0 ≤ W) :
    Cost (block p L W) W := by
  have h := Cost.sum (range L) (fun i ↦ (single (↑(L*p+i) : ℤ) (W/L) : Weight))
    (fun _ _ ↦ Cost.single _ _ (by positivity))
  rw [card_range, mul_div_cancel₀ _ (by positivity : (L:ℝ) ≠ 0)] at h
  exact h

theorem profile_cost (S : Finset ℕ) (L : ℕ) (W : ℝ) (hL : 0 < L) (hW : 0 ≤ W) :
    Cost (profile S L W) (S.card * W) :=
  Cost.sum S _ fun p _ ↦ block_cost p L W hL hW

private theorem block_zero {t : ℤ} {p L : ℕ} {W : ℝ}
    (h : t.toNat / L ≠ p) : (block p L W).coeff t = 0 := by
  rw [block, eval_sum]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [coeff_single, Finsupp.single_apply, ite_eq_right]
  intro heq
  subst t
  rw [Int.toNat_natCast, Nat.mul_add_div (show 0 < L from
    Nat.lt_of_le_of_lt (Nat.zero_le i) (mem_range.mp hi)),
    Nat.div_eq_of_lt (mem_range.mp hi), add_zero] at h
  contradiction

theorem profile_sup (S : Finset ℕ) (L : ℕ) (W : ℝ) (hW : 0 ≤ W) (t : ℤ) :
    |(profile S L W).coeff t| ≤ W/L := by
  rw [profile, eval_sum]
  by_cases h : t.toNat / L ∈ S
  · rw [sum_eq_single_of_mem _ h (fun i _ hi ↦ block_zero hi.symm), block, eval_sum]
    let j := t.toNat % L
    by_cases hj : j ∈ range L
    · rw [sum_eq_single_of_mem _ hj]
      · rw [coeff_single, Finsupp.single_apply]
        split
        · exact (abs_of_nonneg (by positivity)).le
        · simp; positivity
      · intro i hi hij
        rw [coeff_single, Finsupp.single_apply, ite_eq_right]
        intro heq
        have hn := congrArg Int.toNat heq
        rw [Int.toNat_natCast] at hn
        apply hij
        unfold j
        exact (show i = (L*(t.toNat / L) + i) % L by
          simp [Nat.mod_eq_of_lt (mem_range.mp hi)]).trans (congrArg (· % L) hn)
    · have : L = 0 := by
        by_contra hn
        exact hj (mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)))
      simp [this]
  · rw [sum_eq_zero fun i hi ↦ block_zero (by rintro rfl; contradiction), abs_zero]
    positivity

def changeAt (L : ℕ) (W : ℝ) (p : ℕ) (z : Offset) : Weight :=
  profile (kids p z) L (W/R) - block p (Q*L) W

private theorem chunk_eight (f : ℕ → Weight) (b : ℕ) :
    (∑ z : Offset, ∑ j ∈ range b, f (8*j + z.val)) = ∑ i ∈ range (b*8), f i := by
  rw [sum_comm, chunk]
  exact sum_congr rfl fun j _ ↦ Fin.sum_univ_eq_sum_range (fun z ↦ f (8*j+z)) 8

private theorem eight_block (p L : ℕ) (W : ℝ) :
    (8:ℕ) • block p L (W/Q) = block p L (W/R) := by
  rw [block, block, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_single, nsmul_eq_mul]
  congr 1
  norm_num [Q_def, R_def]
  ring

private theorem radix_eq : R * 8 = Q := by rw [R_def, Q_def]

theorem change_zero (L : ℕ) (W : ℝ) (p : ℕ) :
    ∑ z : Offset, changeAt L W p z = 0 := by
  have hk (z : Offset) : profile (kids p z) L (W/R) =
      ∑ j ∈ range R, block (Q*p + (8*j+z.val)) L (W/R) := by
    rw [profile, kids, sum_image (child_inj p z).injOn]
    rfl
  unfold changeAt
  rw [sum_sub_distrib, sum_congr rfl (fun z _ ↦ hk z)]
  rw [chunk_eight (fun i ↦ block (Q*p+i) L (W/R)), radix_eq,
    block_split, sum_const, card_univ, Fintype.card_fin, smul_sum, sub_eq_zero]
  exact sum_congr rfl fun i _ ↦ (eight_block _ _ _).symm

theorem change_sum (S : Finset ℕ) (L : ℕ) (W : ℝ) (z : ℕ → Offset) :
    (∑ p ∈ S, changeAt L W p (z p)) =
      profile (next S z) L (W/R) - profile S (Q*L) W := by
  simp only [changeAt, profile, next, sum_sub_distrib, sum_biUnion (kids_disjoint S z)]

end Erdos41
