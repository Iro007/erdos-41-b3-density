module

public import Erdos41.Counting
public import Erdos41.Digits

/-! Parameters for a single shell. The cost of listing all candidate sets
is less than their combined loss of multiplicity in the final levels. -/

@[expose] public section
namespace Erdos41.SparseSupport
open Finset

def seed (n : ℕ) := 2^(8*n-n/16-10)
def target (n : ℕ) := 1024 * seed n
def factor (n : ℕ) := 2^(1533 * seed n)

theorem seed_pos (n : ℕ) : 0 < seed n := Nat.two_pow_pos _
theorem target_pos (n : ℕ) : 0 < target n := Nat.mul_pos (by decide) (seed_pos n)

theorem Q_pow (n : ℕ) : Q^n = 2^(24*n) := by rw [pow_mul, Q_def]; rfl

theorem prefix_length {n l : ℕ} (hn : 1024 ≤ n) (hl : l ≤ n/4) :
    Q^l ≤ seed n := by
  rw [Q_pow, seed]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem target_eq {n : ℕ} (hn : 1024 ≤ n) : target n = 2^(8*n-n/16) := by
  rw [target, seed, show 1024 = 2^10 from rfl, ← pow_add]
  congr 1
  omega

theorem factor_le (n : ℕ) : 8 * factor n ≤ 8^(512*seed n) := by
  rw [factor, show 8 = 2^3 from rfl, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := seed_pos n; omega)

private theorem double {D : ℕ} (hd : 0 < D) : 2*D^D ≤ (D+1)^D := by
  have h (t : ℕ) : (D+t)*D^t ≤ (D+1)^t*D := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ]
      linarith only [Nat.mul_le_mul_right (D+1) ih, Nat.zero_le (t*D^t)]
  apply Nat.le_of_mul_le_mul_right _ hd
  linarith only [h D]

private theorem start {D r p X : ℕ} (hd : 0 < D) (hr : 0 < r)
    (hx : X ≤ 2^p) (hp : p*D ≤ r) : X * D^r ≤ D*r*(D+1)^r := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hr))
  rw [hk, pow_add, pow_add, ← mul_assoc, Nat.mul_comm p D, pow_mul, pow_mul]
  exact Nat.mul_le_mul (le_trans (Nat.mul_le_mul_right _ hx)
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left (double hd) p))
    (Nat.pow_le_pow_left (Nat.le_succ D) k)

/-- The number of m-element candidates is dominated by a multiplicative
factor for each of the final floor(n/4) refinements. -/
theorem candidate_count {n : ℕ} (hn : 1024 ≤ n) {F : Finset (Finset ℕ)}
    (hF : ∀ A ∈ F, A ⊆ range (3*Q^n) ∧ A.card = target n ∧ Clean A) :
    F.card < factor n ^ (n/4) := by
  let D := 2^(3*(n/16)+37)
  let X := 3*Q^n
  have hr := seed_pos n
  have hd : 0 < D := Nat.two_pow_pos _
  have hx : X+1 ≤ 2^(24*n+2) := by
    rw [pow_add, show X = 3*Q^n from rfl, Q_pow]
    have := Nat.two_pow_pos (24*n)
    omega
  have hq : 24*X ≤ D*seed n^3 := by
    calc
      _ ≤ 2^5*2^(24*n+2) := Nat.mul_le_mul (by decide) (by omega)
      _ = D*seed n^3 := by
        unfold D seed
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have hp : (24*n+2)*D ≤ seed n := by
    calc
      _ ≤ 2^(n+5)*D := by
        refine Nat.mul_le_mul_right _ ?_
        rw [pow_add]
        have : n < 2^n := Nat.lt_two_pow_self
        omega
      _ ≤ seed n := by
        unfold D seed
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have bound := count_clean hr hd hq (m := target n) (by unfold target; omega)
    (start hd hr (Nat.le_of_succ_le hx) hp) hF
  refine lt_of_le_of_lt (bound.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hx _))) ?_
  unfold factor target D
  rw [show (4:ℕ)^(seed n) = (2^2)^(seed n) from rfl, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have hs : 2 + (3*(n/16)+37)*1024 + (24*n+2)*3 < 1533*(n/4) := by omega
  linarith only [Nat.mul_lt_mul_of_pos_right hs hr]

#print axioms candidate_count
end Erdos41.SparseSupport
