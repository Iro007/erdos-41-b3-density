module

public import Erdos41.Layer

/-! Interpolation and summation of the level estimates for signed triples. -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset AddMonoidAlgebra

def orient (b : Bool) (f : Weight) : Weight := if b then rev f else f

theorem orient_sum (b : Bool) (I : Finset ℕ) (f : ℕ → Weight) :
    orient b (∑ i ∈ I, f i) = ∑ i ∈ I, orient b (f i) := by
  cases b <;> simp [orient]

variable {f g h : Weight} {n m k s u v : ℕ}

theorem Estimate.sign (e : Estimate f n s) (b : Bool) : Estimate (orient b f) n s := by
  constructor
  · cases b <;> simpa [orient] using e.mass
  · cases b <;> simpa [orient] using e.en

private theorem mixed (ef : Estimate f n s) :
    mass₂ f ^ 2 * energy f ≤ C^3 * ((1/2:ℝ)^n * (1/2:ℝ)^s)^8 := by
  have := C_pos
  refine (mul_le_mul (pow_le_pow_left₀ (mass₂_nonneg f) ef.mass 2)
    ef.en (energy_nonneg f) (by positivity)).trans ?_
  rw [mul_pow _ _ 8, ← pow_mul, ← pow_mul (1/2:ℝ) s 8, Nat.mul_comm n 8,
    Nat.mul_comm s 8, pow_mul, pow_mul _ 8 s, one_div, inv_pow, inv_pow, inv_pow]
  norm_num
  field_simp
  rw [← pow_mul, Nat.mul_comm s 2, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) s

private theorem end_energy (eh : Estimate h k v) :
    energy h ^ 2 ≤ C^2 * ((2:ℝ)^k * 2^k * (1/2:ℝ)^v)^8 := by
  refine (pow_le_pow_left₀ (energy_nonneg h) eh.en 2).trans ?_
  have := C_pos
  rw [mul_pow _ _ 8, mul_pow _ _ 8, ← pow_mul, Nat.mul_comm k 8, pow_mul,
    ← pow_mul (1/2:ℝ) v 8, Nat.mul_comm v 8, pow_mul, one_div, inv_pow, inv_pow]
  norm_num
  field_simp
  rw [← pow_mul, Nat.mul_comm v 2, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) v

def rate (n m k : ℕ) : ℝ := (1/2:ℝ)^n * (1/2:ℝ)^m * 2^k * 2^k

theorem rate_pos (n m k : ℕ) : 0 < rate n m k := by unfold rate; positivity

theorem triple_increment (ef : Estimate f n s) (eg : Estimate g m u)
    (eh : Estimate h k v) (t : ℤ) :
    |(f*g*h).coeff t| ≤ C * rate n m k * (1/2:ℝ)^s * (1/2:ℝ)^u * (1/2:ℝ)^v := by
  have ha := triple_four f g h t
  have hb := triple_four g f h t
  rw [mul_comm g f] at hb
  have hc := C_pos
  have hr := rate_pos n m k
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  calc
    _ = (f*g*h).coeff t ^ 4 * (f*g*h).coeff t ^ 4 := by
      rw [(show Even 8 from ⟨4,rfl⟩).pow_abs, ← pow_add]
    _ ≤ _ := mul_le_mul ha hb (by positivity) ((by positivity : 0 ≤ (f*g*h).coeff t ^ 4).trans ha)
    _ = (mass₂ f ^ 2 * energy f) * (mass₂ g ^ 2 * energy g) * energy h ^ 2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mixed ef) (mixed eg)
        (mul_nonneg (sq_nonneg _) (energy_nonneg _)) (by positivity))
      (end_energy eh) (by positivity) (by positivity)
    _ = _ := by unfold rate; ring

theorem geometric (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x*b+1 ≤ b)
    (n : ℕ) : ∑ i ∈ range n, x^i ≤ b := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ', pow_zero, ← mul_sum]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ih hx) _).trans h

theorem sum_coeff_bound (I J K : Finset ℕ) (f g h : ℕ → Weight)
    (a b c : ℕ → ℝ) (L : ℝ) (t : ℤ)
    (hb : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K,
      |(f i*g j*h k).coeff t| ≤ L * a i * b j * c k) :
    |((∑ i ∈ I, f i)*(∑ j ∈ J, g j)*(∑ k ∈ K, h k)).coeff t| ≤
      L * (∑ i ∈ I, a i) * (∑ j ∈ J, b j) * (∑ k ∈ K, c k) := by
  simp only [mul_sum, sum_mul, eval_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk ↦ ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj ↦ ?_)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi ↦ hb i hi j hj k hk)

theorem triple_layer (a b c : Bool) (n m k : ℕ) (t : ℤ) :
    |(orient a (layer n) * orient b (layer m) * orient c (layer k)).coeff t| ≤
      (8*C) * rate n m k := by
  unfold layer
  rw [← (shell n).total, ← (shell m).total, ← (shell k).total,
    orient_sum, orient_sum, orient_sum]
  let d := fun i : ℕ ↦ (1/2:ℝ)^i
  refine (sum_coeff_bound _ _ _ _ _ _ d d d (C * rate n m k) _
    (fun i hi j hj l hl ↦ triple_increment
      (((shell n).bound i (Nat.le_of_lt_succ (mem_range.mp hi))).sign a)
      (((shell m).bound j (Nat.le_of_lt_succ (mem_range.mp hj))).sign b)
      (((shell k).bound l (Nat.le_of_lt_succ (mem_range.mp hl))).sign c) t)).trans ?_
  have hd (p : ℕ) : ∑ i ∈ range p, d i ≤ 2 :=
    geometric _ _ (by norm_num) (by norm_num) (by norm_num) p
  have := C_pos
  have := rate_pos n m k
  have hn (i : ℕ) : 0 ≤ ∑ j ∈ range i, d j := sum_nonneg fun _ _ ↦ by unfold d; positivity
  refine le_trans (b := C * rate n m k * 2 * 2 * 2) ?_ (by exact le_of_eq (by ring))
  gcongr <;> apply hd

end Erdos41
