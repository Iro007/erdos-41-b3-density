module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-! Coefficient estimates for finitely supported real weights on the integers. -/

@[expose] public section
noncomputable section
namespace Erdos41
open AddMonoidAlgebra Finset

abbrev Weight := AddMonoidAlgebra ℝ ℤ

def rev : Weight →ₐ[ℝ] Weight :=
  mapDomainAlgHom ℝ ℝ (-AddMonoidHom.id ℤ)

@[simp] theorem coeff_rev (f : Weight) (t : ℤ) : (rev f).coeff t = f.coeff (-t) := by
  change (Finsupp.mapDomain (fun z : ℤ ↦ -z) f.coeff) t = _
  simpa using Finsupp.mapDomain_apply_of_injective (f := fun z : ℤ ↦ -z)
    neg_injective f.coeff (-t)

@[simp] theorem rev_rev (f : Weight) : rev (rev f) = f := by
  ext
  simp

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → Weight) (t : ℤ) :
    (∑ i ∈ s, f i).coeff t = ∑ i ∈ s, (f i).coeff t := by
  simp [coeff_sum]

def corr (f : Weight) : Weight := f * rev f
def mass₂ (f : Weight) : ℝ := (corr f).coeff 0
def energy (f : Weight) : ℝ := mass₂ (corr f)

@[simp] theorem rev_corr (f : Weight) : rev (corr f) = corr f := by
  simp [corr, mul_comm]

@[simp] theorem corr_rev (f : Weight) : corr (rev f) = corr f := by
  simp [corr, mul_comm]

@[simp] theorem corr_mul (f g : Weight) : corr (f*g) = corr f * corr g := by
  simp only [corr, map_mul]
  ring

@[simp] theorem mass₂_rev (f : Weight) : mass₂ (rev f) = mass₂ f := by simp [mass₂]
@[simp] theorem energy_rev (f : Weight) : energy (rev f) = energy f := by simp [energy]

theorem mass₂_eq (f : Weight) : mass₂ f = ∑ i ∈ f.coeff.support, f.coeff i ^ 2 := by
  simp [mass₂, corr, coeff_mul_apply_left, Finsupp.sum, sq]

theorem mass₂_nonneg (f : Weight) : 0 ≤ mass₂ f := by
  rw [mass₂_eq]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_nonneg (f : Weight) : 0 ≤ energy f := mass₂_nonneg _

theorem conv_sq_le (f g : Weight) (t : ℤ) :
    (f*g).coeff t ^ 2 ≤ mass₂ f * mass₂ g := by
  rw [coeff_mul_apply_left, mass₂_eq, mass₂_eq, Finsupp.sum]
  refine (sum_mul_sq_le_sq_mul_sq _ _ (fun i ↦ g.coeff (-i + t))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  let s := f.coeff.support.image fun i ↦ -i + t
  have hinj : Set.InjOn (fun i : ℤ ↦ -i + t) (f.coeff.support : Set ℤ) := by
    intro a _ b _ h
    exact neg_injective (add_right_cancel h)
  rw [← sum_image (f := fun j ↦ g.coeff j ^ 2) hinj]
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := g.coeff.support))
    (fun i _ _ ↦ sq_nonneg (g.coeff i))).trans_eq ?_
  symm
  apply sum_subset subset_union_right
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem mass₂_mul_sq (f g : Weight) :
    mass₂ (f * g) ^ 2 ≤ energy f * energy g := by
  simpa only [mass₂, corr_mul, energy] using conv_sq_le (corr f) (corr g) 0

theorem triple_four (f g h : Weight) (t : ℤ) :
    (f*g*h).coeff t ^ 4 ≤ mass₂ f ^ 2 * energy g * energy h := by
  rw [mul_assoc f, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) (conv_sq_le _ _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (mass₂_mul_sq _ _) (sq_nonneg _)

theorem mass₂_add_three (a b c : Weight) :
    mass₂ (a+b+c) ≤ 3 * (mass₂ a + mass₂ b + mass₂ c) := by
  have aux (f g : Weight) :
      (f * rev g).coeff 0 + (g * rev f).coeff 0 ≤ mass₂ f + mass₂ g := by
    have h := mass₂_nonneg (f-g)
    simp only [mass₂, corr, map_sub, sub_mul, mul_sub, coeff_sub, Finsupp.sub_apply] at *
    linarith
  have x := aux a b
  have y := aux a c
  have z := aux b c
  simp only [mass₂, corr, map_add, add_mul, mul_add, coeff_add, Finsupp.add_apply] at *
  linarith

/-- Multiplication by f sends every bounded coefficient array to one bounded by B
times the input bound. We only need this for sums and differences of point masses. -/
def Cost (f : Weight) (B : ℝ) : Prop :=
  ∀ (g : Weight) (C : ℝ), (∀ t, |g.coeff t| ≤ C) → ∀ t, |(f*g).coeff t| ≤ B*C

theorem Cost.single (x : ℤ) (b : ℝ) (hb : 0 ≤ b) : Cost (single x b) b := by
  intro g C hg t
  rw [coeff_single_mul_apply, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (hg _) hb

theorem Cost.sum {ι : Type*} (s : Finset ι) (f : ι → Weight) {B : ℝ}
    (h : ∀ i ∈ s, Cost (f i) B) :
    Cost (∑ i ∈ s, f i) (s.card * B) := by
  intro g C hg t
  rw [sum_mul, eval_sum, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi ↦ h i hi g C hg t)

theorem Cost.sub {f g : Weight} {B D : ℝ} (hf : Cost f B) (hg : Cost g D) :
    Cost (f-g) (B+D) := by
  intro u C hu t
  rw [sub_mul, coeff_sub, Finsupp.sub_apply, add_mul]
  exact (abs_sub ..).trans (add_le_add (hf u C hu t) (hg u C hu t))

theorem Cost.rev {f : Weight} {B : ℝ} (hf : Cost f B) : Cost (rev f) B := by
  intro g C hg t
  have h := hf (Erdos41.rev g) C (fun x ↦ by simpa using hg (-x)) (-t)
  rwa [← coeff_rev, map_mul, rev_rev] at h

theorem Cost.mass₂ {f : Weight} {B D : ℝ} (hf : Cost f B) (hd : ∀ t, |f.coeff t| ≤ D) :
    mass₂ f ≤ B*D := by
  rw [Erdos41.mass₂, ← corr_rev f, corr, rev_rev]
  exact (le_abs_self _).trans (hf.rev f D hd _)

theorem Cost.energy {f : Weight} {B D : ℝ} (hf : Cost f B) (hd : ∀ t, |f.coeff t| ≤ D) :
    energy f ≤ B^3*D := by
  have h : ∀ t, |(Erdos41.rev f * f).coeff t| ≤ B*D := hf.rev f D hd
  have h' := hf (Erdos41.rev f * f) _ h
  have h'' := hf.rev _ _ h' 0
  rw [show Erdos41.rev f * (f * (Erdos41.rev f * f)) = corr (corr f) by
    rw [corr, rev_corr, corr]; ring] at h''
  exact (le_abs_self _).trans (h''.trans_eq (by ring))

end Erdos41
