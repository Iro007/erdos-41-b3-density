module

public import Erdos41.Penalty

/-! The change in a whole level uses the quadratic selection bound for energy.
Its squared mass needs only a bound on the largest individual coefficient. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

def amp (n s : ℕ) : ℝ := (P:ℝ)^n / (R:ℝ)^s

def level (S : Finset ℕ) (n s : ℕ) := profile S (Q^(n-s)) (amp n s)

def C : ℝ := 2^32
theorem C_pos : 0 < C := by norm_num [C]

structure Estimate (f : Weight) (n s : ℕ) : Prop where
  mass : mass₂ f ≤ C * 8^s / (256:ℝ)^n
  en : energy f ≤ C * 256^n / (262144:ℝ)^s

theorem amp_pos (n s : ℕ) : 0 < amp n s := by
  have := R_pos
  have := P_pos
  unfold amp
  positivity

theorem amp_succ (n s : ℕ) : amp n (s+1) = amp n s / R := by
  rw [amp, amp, pow_succ, div_div]

theorem amp_eq {n s : ℕ} (hs : s ≤ n) :
    amp n s / ↑(Q^(n-s)) = (8:ℝ)^s / (256^n)^2 := by
  rw [amp, Nat.cast_pow, div_div, div_eq_div_iff]
  · rw [← mul_assoc, ← mul_pow, show 8 * (R : ℝ) = Q by norm_num [R_def, Q_def],
      ← pow_add, Nat.add_sub_of_le hs, ← pow_mul, Nat.mul_comm n 2, pow_mul,
      show (P : ℝ) = 256 by norm_num [P], ← mul_pow,
      show (256 : ℝ) * 256^2 = Q by norm_num [Q_def]]
  · have := Q_pos
    have := R_pos
    positivity
  · positivity

theorem level_cost {S : Finset ℕ} {s : ℕ} (n : ℕ) (hs : S.card = R^s) :
    Cost (level S n s) ((256:ℝ)^n) := by
  have := Q_pos
  have := R_pos
  have h := profile_cost S (Q^(n-s)) _ (by positivity) (amp_pos n s).le
  rw [hs, Nat.cast_pow, amp, mul_div_cancel₀ _ (by positivity : (R:ℝ)^s ≠ 0),
    show (P:ℝ) = 256 by norm_num [P]] at h
  exact h

theorem level_sup (S : Finset ℕ) {n s : ℕ} (hs : s ≤ n) (t : ℤ) :
    |(level S n s).coeff t| ≤ (8:ℝ)^s / (256^n)^2 := by
  rw [← amp_eq hs]
  exact profile_sup _ _ _ (amp_pos n s).le _

theorem level_start (n : ℕ) : Estimate (level {2} n 0) n 0 := by
  have hc := level_cost (S := {2}) (s := 0) n (by simp)
  have hs := level_sup {2} (Nat.zero_le n)
  constructor
  · refine (hc.mass₂ hs).trans ?_
    field_simp
    norm_num [C]
  · refine (hc.energy hs).trans ?_
    field_simp
    norm_num [C]

theorem level_mass {S : Finset ℕ} {n s : ℕ} (hs : s+1 ≤ n) (hcard : S.card = R^s)
    (z : ℕ → Offset) :
    mass₂ (level (next S z) n (s+1) - level S n s) ≤ C * 8^(s+1) / (256:ℝ)^n := by
  have hx : (next S z).card = R^(s+1) := by rw [next_card, hcard, pow_succ]
  have hc := (level_cost n hx).sub (level_cost n hcard)
  have hd (t : ℤ) :
      |(level (next S z) n (s+1) - level S n s).coeff t| ≤
      (8:ℝ)^(s+1) / (256^n)^2 + 8^s / (256^n)^2 := by
    rw [coeff_sub, Finsupp.sub_apply]
    exact (abs_sub ..).trans (add_le_add (level_sup _ hs t) (level_sup _ (by omega) t))
  refine (hc.mass₂ hd).trans ?_
  rw [pow_succ]
  field_simp
  norm_num [C]

private theorem local_energy {L : ℕ} {W : ℝ} (hL : 0 < L) (hW : 0 ≤ W)
    (p : ℕ) (z : Offset) :
    energy (changeAt L W p z) ≤ (W+W)^3 * (W/R/L + W/Q/L) := by
  have := Q_pos
  have := R_pos
  have hc := profile_cost (kids p z) L (W/R) hL (by positivity)
  rw [kids_card, mul_div_cancel₀ _ (by positivity : (R:ℝ) ≠ 0)] at hc
  refine (hc.sub (block_cost p (Q*L) W (by positivity) hW)).energy fun t ↦ ?_
  rw [coeff_sub, Finsupp.sub_apply]
  refine (abs_sub ..).trans (add_le_add (profile_sup _ _ _ (by positivity) _) ?_)
  have h := profile_sup {p} (Q*L) W hW t
  simpa only [profile, sum_singleton, Nat.cast_mul, div_div] using h

theorem refine_guarded {α : Type} (F : Finset α) (parents : α → Finset ℕ)
    (want : α → ℕ → Offset) {S : Finset ℕ} {n s : ℕ}
    (hs : s+1 ≤ n) (hcard : S.card = R^s) :
    ∃ z : ℕ → Offset, Estimate (level (next S z) n (s+1) - level S n s) n (s+1) ∧
      score F parents want S z ≤ 8 * F.card := by
  let L := Q^(n-(s+1))
  have := Q_pos
  have := R_pos
  have hL : 0 < L := by unfold L; positivity
  have hW := amp_pos n s
  have hlen : Q*L = Q^(n-s) := by
    rw [show n-s = n-(s+1)+1 by omega, pow_succ', ← show L = Q^(n-(s+1)) from rfl]
  obtain ⟨z, hz, hz'⟩ := choose_guarded F parents want S (by rw [hcard]; positivity)
    (changeAt L (amp n s)) (change_zero _ _)
    (hb := local_energy hL hW.le) (by positivity)
  refine ⟨z, ⟨level_mass hs hcard z, ?_⟩, hz'⟩
  rw [change_sum, hlen, ← amp_succ, hcard, Nat.cast_pow] at hz
  refine hz.trans ?_
  rw [show amp n s / (Q:ℝ) / L = 8^s / ((256:ℝ)^n)^2 by
    rw [div_div, ← Nat.cast_mul, hlen, amp_eq (by omega)], amp_eq hs,
    pow_succ (8:ℝ) s, pow_succ (262144:ℝ) s,
    amp, show (P:ℝ) = 256 by norm_num [P],
    show (R:ℝ)^s = 8^s * (262144:ℝ)^s by rw [← mul_pow]; norm_num [R_def]]
  field_simp
  norm_num [C]

theorem refine_level {S : Finset ℕ} {n s : ℕ} (hs : s+1 ≤ n) (hcard : S.card = R^s) :
    ∃ z : ℕ → Offset, Estimate (level (next S z) n (s+1) - level S n s) n (s+1) := by
  obtain ⟨z,hz,_⟩ := refine_guarded (∅ : Finset ℕ) (fun _ ↦ ∅) (fun _ _ ↦ 0) hs hcard
  exact ⟨z,hz⟩

end Erdos41
