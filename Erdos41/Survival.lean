module

public import Erdos41.Parameters
public import Erdos41.Levels

/-! Simultaneously exclude all large sets with unique triple sums. -/

@[expose] public section
noncomputable section
namespace Erdos41.SparseSupport
open Finset

def prefixes (l : ℕ) (A : Finset ℕ) := A.image (· / Q^l)

theorem representative (l : ℕ) (A : Finset ℕ) (p : ℕ) (hp : p ∈ prefixes l A) :
    ∃ a ∈ A, a / Q^l = p ∧ ∀ b ∈ A, b / Q^l = p → a ≤ b := by
  let S := A.filter (fun x ↦ x / Q^l = p)
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  have hn : S.Nonempty := ⟨x, mem_filter.mpr ⟨hx,he⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp (min'_mem S hn)
  exact ⟨_,ha,ha',fun b hb he ↦ min'_le S b (mem_filter.mpr ⟨hb,he⟩)⟩

def rep (l : ℕ) (A : Finset ℕ) (p : ℕ) : ℕ :=
  if hp : p ∈ prefixes l A then (representative l A p hp).choose else 0

private theorem rep_spec {l p : ℕ} {A : Finset ℕ} (hp : p ∈ prefixes l A) :
    rep l A p ∈ A ∧ rep l A p / Q^l = p ∧
    ∀ b ∈ A, b / Q^l = p → rep l A p ≤ b := by
  rw [rep, dite_eq_left hp]
  exact (representative l A p hp).choose_spec

/-- Each nonrepresentative yields a distinct positive difference below Q^l. -/
theorem many_prefixes {A : Finset ℕ} (h : Clean A) (l : ℕ) :
    A.card ≤ (prefixes l A).card + Q^l := by
  let a (x : ℕ) := rep l A (x / Q^l)
  have hp {x} (hx : x ∈ A) : x / Q^l ∈ prefixes l A := mem_image_of_mem _ hx
  have aux {x} (hx : x ∈ A) : a x ∈ A ∧ a x ≤ x ∧ x - a x < Q^l := by
    obtain ⟨ha,he,hmin⟩ := rep_spec (hp hx)
    have hle := hmin x hx rfl
    refine ⟨ha,hle,?_⟩
    change a x ≤ x at hle
    change a x / Q^l = x / Q^l at he
    have h1 := Nat.div_add_mod (a x) (Q^l)
    rw [he] at h1
    refine lt_of_le_of_lt (Nat.sub_le_iff_le_add.mpr ?_) (Nat.mod_lt x (pow_pos Q_pos l))
    linarith only [Nat.div_add_mod x (Q^l), h1, Nat.zero_le (a x % Q^l)]
  let code (x : ℕ) : ℕ ⊕ ℕ :=
    if x = a x then .inl (x / Q^l) else .inr (x - a x)
  have he : ((prefixes l A).disjSum (range (Q^l))).card = (prefixes l A).card + Q^l := by
    rw [card_disjSum, card_range]
  rw [← he]
  refine card_le_card_of_injOn code ?_ ?_
  · intro x hx
    simp only [code, mem_coe]
    split
    · exact inl_mem_disjSum.mpr (hp hx)
    · exact inr_mem_disjSum.mpr (mem_range.mpr (aux hx).2.2)
  intro x hx y hy eq
  obtain ⟨ha,hx',_⟩ := aux hx
  obtain ⟨hb,hy',_⟩ := aux hy
  dsimp only [code] at eq
  split at eq <;> split at eq <;> simp at eq
  · have : a x = a y := congrArg (rep l A) eq
    omega
  · exact h.diff hx ha hy hb (by assumption) (by omega)

open scoped Classical in
def live (n l : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (powersetCard (target n) (range (3*Q^n))).filter fun A ↦ Clean A ∧ prefixes l A ⊆ S

variable {n l : ℕ} {A S : Finset ℕ} {z : ℕ → Offset}

theorem mem_live : A ∈ live n l S ↔
    (A ⊆ range (3*Q^n) ∧ A.card = target n) ∧ Clean A ∧ prefixes l A ⊆ S := by
  classical
  rw [live, mem_filter, mem_powersetCard]

def wish (l : ℕ) (A : Finset ℕ) (p : ℕ) : Offset :=
  ⟨rep (l+1) A p / Q^l % 8, Nat.mod_lt _ (by decide)⟩

private theorem prev {x : ℕ} (hx : x / Q^l ∈ next S z) :
    x / Q^(l+1) ∈ S ∧ x / Q^l % 8 = (z (x / Q^(l+1))).val := by
  obtain ⟨p,hp,hk⟩ := mem_biUnion.mp hx
  have hr := kids_range hk
  have he : x / Q^(l+1) = p := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]
      exact hr.1
    · rw [Nat.succ_mul, mul_comm p]
      exact hr.2
  rw [he]
  obtain ⟨i,_,ht⟩ := mem_image.mp hk
  unfold child at ht
  refine ⟨hp,?_⟩
  rw [Q_def] at ht ⊢
  omega

private theorem earlier (ha : A ∈ live n l (next S z)) : A ∈ live n (l+1) S := by
  obtain ⟨h1,h2,h3⟩ := mem_live.mp ha
  refine mem_live.mpr ⟨h1,h2,?_⟩
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact (prev (x := x) (l := l) (h3 (mem_image_of_mem _ hx))).1

private theorem survivor (ha : A ∈ live n l (next S z)) :
    ∏ i ∈ S, ticket (prefixes (l+1) A) (wish l A) i (z i) =
      (8:ℝ)^(prefixes (l+1) A).card := by
  have hs := (mem_live.mp (earlier ha)).2.2
  rw [← prod_subset hs (by intro i _ hi; simp [ticket,hi])]
  refine (prod_congr rfl ?_).trans (prod_const (b := (8:ℝ)))
  intro p hp
  obtain ⟨hr,he,_⟩ := rep_spec hp
  have hx := (mem_live.mp ha).2.2 (mem_image_of_mem (· / Q^l) hr)
  have hd := (prev (l := l) (x := rep (l+1) A p) hx).2
  rw [he] at hd
  have hw : z p = wish l A p := Fin.ext hd.symm
  simp [ticket,hp,hw]

theorem reduce_live {s : ℕ} (hn : 1024 ≤ n) (hl : l+1 ≤ n/4) (he : n = s+(l+1))
    (hcard : S.card = R^s) :
    ∃ z : ℕ → Offset, Estimate (level (next S z) n (s+1) - level S n s) n (s+1) ∧
      factor n * (live n l (next S z)).card ≤ (live n (l+1) S).card := by
  let F := live n (l+1) S
  obtain ⟨z,hz,hh⟩ := refine_guarded F (prefixes (l+1)) (wish l) (n := n)
    (by omega) hcard
  refine ⟨z,hz,?_⟩
  let G := live n l (next S z)
  have sub : G ⊆ F := fun _ ha ↦ earlier ha
  have lb : (8:ℝ) * factor n * G.card ≤ 8 * F.card := by
    refine le_trans ?_ hh
    calc
      _ = ∑ _ ∈ G, (8:ℝ)*factor n := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ A ∈ G, ∏ i ∈ S, ticket (prefixes (l+1) A) (wish l A) i (z i) := by
        refine sum_le_sum fun A ha ↦ ?_
        rw [survivor ha]
        obtain ⟨⟨_,hc⟩,h,_⟩ := mem_live.mp ha
        have many := many_prefixes h (l+1)
        have hq := prefix_length hn hl
        rw [hc,target] at many
        exact_mod_cast (factor_le n).trans (Nat.pow_le_pow_right (by decide)
          (show 512*seed n ≤ (prefixes (l+1) A).card by omega))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ ticket_nonneg ..)
  rw [mul_assoc] at lb
  exact_mod_cast le_of_mul_le_mul_left lb (by norm_num : (0:ℝ)<8)

#print axioms reduce_live
end Erdos41.SparseSupport
