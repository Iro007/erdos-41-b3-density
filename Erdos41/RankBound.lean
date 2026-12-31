module

public import Erdos41.RankKernel

/-! Unconditional rank-deficit upper bound for Erdős #41:
for every `B₃` set `A ⊆ ℕ` (unique unordered triple sums, repetitions allowed),
`liminf_{N → ∞} A(N) / N^(1/3) < 1129 / 1000`.

Combines:
1. `Erdos41.RankKernel` (sharp 3-piece Laurent minorant `Fkern`, convexity of
   `Hy`, discrete rank-shifting lemmas, and rank-deficit tangents).
2. A closed-form geometric strip tangent decomposition (`q = 99 / 100`, `M = 1200`).
3. A pure-`Nat` fueled binary-tree + quadtree kernel certificate (`N₀ = 50`,
   2 refinement levels, 1671 leaves, zero `native_decide`, zero custom axioms). -/

@[expose] public section
noncomputable section
namespace Erdos41
open Finset

/-! ## Section 1: Pure-`Nat` fueled binary-tree + quadtree kernel certificate -/

private def sumBin (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, lo, 1 => f lo
  | 0, _, _ => 0
  | k + 1, lo, len =>
    let half := len / 2
    sumBin f k lo half + sumBin f k (lo + half) (len - half)

private theorem sumBin_eq (f : ℕ → ℕ) :
    ∀ k lo len, len ≤ 2 ^ k → sumBin f k lo len = ∑ i ∈ Ico lo (lo + len), f i
  | 0, lo, len, h => by
    have : len = 0 ∨ len = 1 := by simp at h; omega
    rcases this with rfl | rfl <;> simp [sumBin]
  | k + 1, lo, 0, _ => by simp [sumBin]
  | k + 1, lo, 1, _ => by simp [sumBin]
  | k + 1, lo, n + 2, h => by
    simp only [sumBin]
    have hhalf_le : (n + 2) / 2 ≤ 2 ^ k := by rw [pow_succ] at h; omega
    have hrem_le : n + 2 - (n + 2) / 2 ≤ 2 ^ k := by rw [pow_succ] at h; omega
    rw [sumBin_eq f k lo ((n + 2) / 2) hhalf_le,
      sumBin_eq f k (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) hrem_le]
    have hsplit : Ico lo (lo + (n + 2)) =
        Ico lo (lo + (n + 2) / 2) ∪
          Ico (lo + (n + 2) / 2) (lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2)) := by
      ext x; simp only [mem_Ico, mem_union]; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega)]

private def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def sumBin3 (f : ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | _, _, 0 => (0, 0, 0)
  | _, lo, 1 => f lo
  | 0, _, _ => (0, 0, 0)
  | k + 1, lo, len =>
    let half := len / 2
    add3 (sumBin3 f k lo half) (sumBin3 f k (lo + half) (len - half))

private theorem sumBin3_eq (f : ℕ → ℕ × ℕ × ℕ) :
    ∀ k lo len, len ≤ 2 ^ k →
      (sumBin3 f k lo len).1 = ∑ i ∈ Ico lo (lo + len), (f i).1 ∧
      (sumBin3 f k lo len).2.1 = ∑ i ∈ Ico lo (lo + len), (f i).2.1 ∧
      (sumBin3 f k lo len).2.2 = ∑ i ∈ Ico lo (lo + len), (f i).2.2
  | 0, lo, len, h => by
    have : len = 0 ∨ len = 1 := by simp at h; omega
    rcases this with rfl | rfl <;> simp [sumBin3]
  | k + 1, lo, 0, _ => by simp [sumBin3]
  | k + 1, lo, 1, _ => by simp [sumBin3]
  | k + 1, lo, n + 2, h => by
    simp only [sumBin3, add3]
    have hhalf_le : (n + 2) / 2 ≤ 2 ^ k := by rw [pow_succ] at h; omega
    have hrem_le : n + 2 - (n + 2) / 2 ≤ 2 ^ k := by rw [pow_succ] at h; omega
    obtain ⟨a1, a2, a3⟩ := sumBin3_eq f k lo ((n + 2) / 2) hhalf_le
    obtain ⟨b1, b2, b3⟩ := sumBin3_eq f k (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) hrem_le
    have hsplit : Ico lo (lo + (n + 2)) =
        Ico lo (lo + (n + 2) / 2) ∪
          Ico (lo + (n + 2) / 2) (lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2)) := by
      ext x; simp only [mem_Ico, mem_union]; omega
    have hdisj : Disjoint (Ico lo (lo + (n + 2) / 2))
        (Ico (lo + (n + 2) / 2) (lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2))) := by
      rw [disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega
    refine ⟨by rw [a1, b1, hsplit, sum_union hdisj],
            by rw [a2, b2, hsplit, sum_union hdisj],
            by rw [a3, b3, hsplit, sum_union hdisj]⟩

private def certS : ℕ := 1000000000
private def certQ : ℕ := 10000
private def certN0 : ℕ := 50
private def certJmax : ℕ := 46
private def certKrat : ℕ := 21403
private def certGrat : ℕ := 300908
private def certErrRat : ℕ := 8786
private def certTarget : ℕ := 2607200000

private def lossLow (D H qv : ℕ) : ℕ :=
  if 2 * qv * qv * H > qv * certQ * D then 2 * qv * qv * H - qv * certQ * D else 0

private def lossHigh (D U L qv : ℕ) : ℕ :=
  let b1 := (qv * certQ * D * U + (L - D) - 1) / (L - D)
  let b2 := (U * (qv * certQ + 2 * qv * qv) * D + L - 1) / L
  if b1 ≥ b2 then b1 else b2

/-- Winning slope selector (syntax-level independent of `B`). -/
private def bestSlopeLow (D U H P : ℕ) (qs : List ℕ) : ℕ :=
  let step (best : ℕ × ℕ) (qv : ℕ) : ℕ × ℕ :=
    if qv = 0 then best
    else
      let posA := 1000 * qv * certQ * D
      let negA := P * qv * qv * (D - U) + (1000 - P) * lossLow D H qv
      if posA > negA ∧ posA - negA > best.1 then (posA - negA, qv) else best
  (qs.foldl step (0, 0)).2

private def evalSlopeLow (D U H B den qv : ℕ) : ℕ × ℕ :=
  if qv = 0 then (0, 0)
  else
    let bp := 1000 * qv * certQ * D
    let bn := B * qv * qv * (D - U) + (1000 - B) * lossLow D H qv
    if bp ≥ bn then (((bp - bn) * certS) / den, 0)
    else (0, ((bn - bp) * certS + den - 1) / den)

private def bestSlopeHigh (D U L P : ℕ) (qs : List ℕ) : ℕ :=
  let step (best : ℕ × ℕ) (qv : ℕ) : ℕ × ℕ :=
    if qv = 0 then best
    else
      let posA := 2000 * qv * certQ * D
      let negA := P * qv * qv * (U - D) + (1000 - P) * lossHigh D U L qv
      if posA > negA ∧ posA - negA > best.1 then (posA - negA, qv) else best
  (qs.foldl step (0, 0)).2

private def evalSlopeHigh (D U L B den qv : ℕ) : ℕ × ℕ :=
  if qv = 0 then (0, 0)
  else
    let bp := 2000 * qv * certQ * D
    let bn := B * qv * qv * (U - D) + (1000 - B) * lossHigh D U L qv
    if bp ≥ bn then (((bp - bn) * certS) / den, 0)
    else (0, ((bn - bp) * certS + den - 1) / den)

private def candsLow (D U H P : ℕ) : List ℕ :=
  [(certQ * D) / (2 * H),
   if D > U then (500 * certQ * D) / (P * (D - U)) else 0,
   ((2000 - P) * certQ * D) / (2 * (P * (D - U) + 2 * (1000 - P) * H))]

private def candsHigh (D U L P : ℕ) : List ℕ :=
  [(certQ * D) / (2 * (L - D)),
   ((1000 + P) * certQ * D) / (2 * (P * (U - D) + 2 * (1000 - P) * D)),
   if 2000 * (L - D) > (1000 - P) * U then
     ((2000 * (L - D) - (1000 - P) * U) * certQ * D) / (2 * P * (U - D) * (L - D))
   else 0]

private def evalLeaf (N i j P B : ℕ) : ℕ × ℕ × ℕ :=
  let D := 4 * N ^ 3
  let Cx := (i + 1) ^ 4 - i ^ 4
  let Cy := (j + 1) ^ 4 - j ^ 4
  let inv1 := (certS * D) / (N * N * (D - Cy + Cx))
  let U := Cx + Cy
  let L := 4 * (i ^ 3 + j ^ 3)
  let H := 4 * ((i + 1) ^ 3 + (j + 1) ^ 3)
  let den := N * N * 1000 * certQ * certQ * D
  let p :=
    if H ≤ D then evalSlopeLow D U H B den (bestSlopeLow D U H P (candsLow D U H P))
    else if L > D then evalSlopeHigh D U L B den (bestSlopeHigh D U L P (candsHigh D U L P))
    else (0, 0)
  (inv1, p.1, p.2)

private def isNearQuad (N i j : ℕ) : Bool :=
  let Lnum := i ^ 3 + j ^ 3
  let Hnum := (i + 1) ^ 3 + (j + 1) ^ 3
  let N3 := N ^ 3
  let diffL := if Lnum ≥ N3 then Lnum - N3 else N3 - Lnum
  let diffH := if Hnum ≥ N3 then Hnum - N3 else N3 - Hnum
  (Lnum ≤ N3 && N3 < Hnum) || diffL * 100 < 8 * N3 || diffH * 100 < 8 * N3

private def evalQuad (depth N i j P B : ℕ) : ℕ × ℕ × ℕ :=
  match depth with
  | 0 => evalLeaf N i j P B
  | d + 1 =>
    if isNearQuad N i j then
      add3 (add3 (evalQuad d (2 * N) (2 * i) (2 * j) P B)
                 (evalQuad d (2 * N) (2 * i + 1) (2 * j) P B))
           (add3 (evalQuad d (2 * N) (2 * i) (2 * j + 1) P B)
                 (evalQuad d (2 * N) (2 * i + 1) (2 * j + 1) P B))
    else evalLeaf N i j P B

private def inv3Row (j : ℕ) : ℕ :=
  let D0 := 4 * certN0 ^ 3
  let Cy := (j + 1) ^ 4 - j ^ 4
  let off := sumBin (fun i ↦
    let Cx := (i + 1) ^ 4 - i ^ 4
    (certS * D0) / (certN0 * certN0 * (D0 + Cy - Cx))) 6 0 j
  let N1 := 2 * certN0
  let D1 := 4 * N1 ^ 3
  let Cx0 := (2 * j + 1) ^ 4 - (2 * j) ^ 4
  let Cy1 := (2 * j + 2) ^ 4 - (2 * j + 1) ^ 4
  let diag3 := (certS * D1) / (N1 * N1 * (D1 + Cy1 - Cx0)) +
    (certS * D1) / (2 * N1 * N1 * (D1 + 2 * Cx0)) +
    (certS * D1) / (2 * N1 * N1 * (D1 + 2 * Cy1))
  let diag1 := if j < certJmax then certS / (2 * certN0 * certN0) else 0
  off + diag3 + diag1

private def certVal (P B T_P : ℕ) : ℕ × ℕ :=
  let inv3 := sumBin inv3Row 6 0 certN0
  let qrow (j : ℕ) := sumBin3 (fun i ↦ evalQuad 2 certN0 i j P B) 6 0 j
  let qt := sumBin3 qrow 6 0 certJmax
  let inv := inv3 + qt.1
  let invScaled := (inv * (2 * P - B) * 1000) / (P * P)
  let tailPos := (certKrat * certGrat * T_P * (5 * P - 2 * B)) /
    (10000 * 100000 * 3 * P)
  let tailNeg := (certErrRat * certS + 100000 - 1) / 100000
  (invScaled + qt.2.1 + tailPos, qt.2.2 + tailNeg)

-- Pure kernel reduction (zero native_decide, zero custom axioms)
private theorem cert_e1 : (certVal 960 0 214997582).1 > certTarget + (certVal 960 0 214997582).2 := by
  decide
private theorem cert_e2 : (certVal 960 966 214997582).1 > certTarget + (certVal 960 966 214997582).2 := by
  decide
private theorem cert_e3 : (certVal 971 966 213370763).1 > certTarget + (certVal 971 966 213370763).2 := by
  decide
private theorem cert_e4 : (certVal 971 1000 213370763).1 > certTarget + (certVal 971 1000 213370763).2 := by
  decide

/-! ## Section 2: Exact real affine minorant matching `certVal` -/

private def inv3RowReal (j : ℕ) : ℝ :=
  let D0 : ℝ := 4 * (certN0 : ℝ) ^ 3
  let Cy : ℝ := ((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4
  let off := ∑ i ∈ range j,
    let Cx : ℝ := ((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4
    D0 / ((certN0 : ℝ) ^ 2 * (D0 + Cy - Cx))
  let N1 : ℝ := 2 * (certN0 : ℝ)
  let D1 : ℝ := 4 * N1 ^ 3
  let Cx0 : ℝ := (2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4
  let Cy1 : ℝ := (2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4
  let diag3 := D1 / (N1 ^ 2 * (D1 + Cy1 - Cx0)) +
    D1 / (2 * N1 ^ 2 * (D1 + 2 * Cx0)) +
    D1 / (2 * N1 ^ 2 * (D1 + 2 * Cy1))
  let diag1 : ℝ := if j < certJmax then 1 / (2 * (certN0 : ℝ) ^ 2) else 0
  off + diag3 + diag1

private def leafInvReal (N i j : ℕ) : ℝ :=
  let D : ℝ := 4 * (N : ℝ) ^ 3
  let Cx : ℝ := ((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4
  let Cy : ℝ := ((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4
  D / ((N : ℝ) ^ 2 * (D - Cy + Cx))

private def leafSignedReal (N i j P : ℕ) (a : ℝ) : ℝ :=
  let D : ℕ := 4 * N ^ 3
  let Cx : ℕ := (i + 1) ^ 4 - i ^ 4
  let Cy : ℕ := (j + 1) ^ 4 - j ^ 4
  let U : ℕ := Cx + Cy
  let L : ℕ := 4 * (i ^ 3 + j ^ 3)
  let H : ℕ := 4 * ((i + 1) ^ 3 + (j + 1) ^ 3)
  let den : ℝ := (N : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (D : ℝ)
  if H ≤ D then
    let qv := bestSlopeLow D U H P (candsLow D U H P)
    if qv = 0 then 0
    else
      ((1000 * (qv : ℝ) * certQ * D) -
        (1000 * a * (qv : ℝ) ^ 2 * ((D : ℝ) - U) +
         (1000 - 1000 * a) * (lossLow D H qv : ℝ))) / den
  else if L > D then
    let qv := bestSlopeHigh D U L P (candsHigh D U L P)
    if qv = 0 then 0
    else
      ((2000 * (qv : ℝ) * certQ * D) -
        (1000 * a * (qv : ℝ) ^ 2 * ((U : ℝ) - D) +
         (1000 - 1000 * a) * (lossHigh D U L qv : ℝ))) / den
  else 0

private def quadInvReal (depth N i j : ℕ) : ℝ :=
  match depth with
  | 0 => leafInvReal N i j
  | d + 1 =>
    if isNearQuad N i j then
      quadInvReal d (2 * N) (2 * i) (2 * j) +
      quadInvReal d (2 * N) (2 * i + 1) (2 * j) +
      quadInvReal d (2 * N) (2 * i) (2 * j + 1) +
      quadInvReal d (2 * N) (2 * i + 1) (2 * j + 1)
    else leafInvReal N i j

private def quadSignedReal (depth N i j P : ℕ) (a : ℝ) : ℝ :=
  match depth with
  | 0 => leafSignedReal N i j P a
  | d + 1 =>
    if isNearQuad N i j then
      quadSignedReal d (2 * N) (2 * i) (2 * j) P a +
      quadSignedReal d (2 * N) (2 * i + 1) (2 * j) P a +
      quadSignedReal d (2 * N) (2 * i) (2 * j + 1) P a +
      quadSignedReal d (2 * N) (2 * i + 1) (2 * j + 1) P a
    else leafSignedReal N i j P a

private def FReal (P T_P : ℕ) (a : ℝ) : ℝ :=
  let p : ℝ := (P : ℝ) / 1000
  let inv := (∑ j ∈ range certN0, inv3RowReal j) +
    ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j
  let signed := ∑ j ∈ range certJmax, ∑ i ∈ range j, quadSignedReal 2 certN0 i j P a
  let tail := (certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) *
    ((T_P : ℝ) / certS) * (5 * p - 2 * a) / (3 * p) - (certErrRat : ℝ) / 100000
  inv * (2 * p - a) / p ^ 2 + signed + tail

private theorem isAffine_add {f g : ℝ → ℝ}
    (hf : ∃ c₁ c₀ : ℝ, ∀ a, f a = c₁ * a + c₀)
    (hg : ∃ c₁ c₀ : ℝ, ∀ a, g a = c₁ * a + c₀) :
    ∃ c₁ c₀ : ℝ, ∀ a, f a + g a = c₁ * a + c₀ := by
  obtain ⟨a₁, a₀, ha⟩ := hf; obtain ⟨b₁, b₀, hb⟩ := hg
  exact ⟨a₁ + b₁, a₀ + b₀, fun a ↦ by rw [ha, hb]; ring⟩

private theorem isAffine_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ∃ c₁ c₀ : ℝ, ∀ a, f i a = c₁ * a + c₀) :
    ∃ c₁ c₀ : ℝ, ∀ a, ∑ i ∈ s, f i a = c₁ * a + c₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun _ ↦ by simp⟩
  | insert x t hx ih =>
    simp only [sum_insert hx]
    exact isAffine_add (hf x (mem_insert_self x t))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem quadSignedReal_affine (depth N i j P : ℕ) :
    ∃ c₁ c₀ : ℝ, ∀ a, quadSignedReal depth N i j P a = c₁ * a + c₀ := by
  have hleaf (N' i' j' : ℕ) : ∃ c₁ c₀ : ℝ, ∀ a, leafSignedReal N' i' j' P a = c₁ * a + c₀ := by
    unfold leafSignedReal
    dsimp only
    split_ifs
    · exact ⟨0, 0, fun _ ↦ by simp⟩
    · refine ⟨-(1000 * (bestSlopeLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
            (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P
            (candsLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P) : ℝ) ^ 2 *
          ((4 * (N' : ℝ) ^ 3) - (((i' + 1) ^ 4 - i' ^ 4 : ℕ) + ((j' + 1) ^ 4 - j' ^ 4 : ℕ))) -
          1000 * (lossLow (4 * N' ^ 3) (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3))
            (bestSlopeLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P
              (candsLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
                (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P)) : ℝ)) /
          ((N' : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (4 * (N' : ℝ) ^ 3)),
        (1000 * (bestSlopeLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
            (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P
            (candsLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P) : ℝ) * (certQ : ℝ) * (4 * (N' : ℝ) ^ 3) -
          1000 * (lossLow (4 * N' ^ 3) (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3))
            (bestSlopeLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P
              (candsLow (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
                (4 * ((i' + 1) ^ 3 + (j' + 1) ^ 3)) P)) : ℝ)) /
          ((N' : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (4 * (N' : ℝ) ^ 3)),
        fun _ ↦ by push_cast; ring⟩
    · exact ⟨0, 0, fun _ ↦ by simp⟩
    · refine ⟨-(1000 * (bestSlopeHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
            (4 * (i' ^ 3 + j' ^ 3)) P
            (candsHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * (i' ^ 3 + j' ^ 3)) P) : ℝ) ^ 2 *
          ((((i' + 1) ^ 4 - i' ^ 4 : ℕ) + ((j' + 1) ^ 4 - j' ^ 4 : ℕ)) - (4 * (N' : ℝ) ^ 3)) -
          1000 * (lossHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
            (4 * (i' ^ 3 + j' ^ 3))
            (bestSlopeHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * (i' ^ 3 + j' ^ 3)) P
              (candsHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
                (4 * (i' ^ 3 + j' ^ 3)) P)) : ℝ)) /
          ((N' : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (4 * (N' : ℝ) ^ 3)),
        (2000 * (bestSlopeHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
            (4 * (i' ^ 3 + j' ^ 3)) P
            (candsHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * (i' ^ 3 + j' ^ 3)) P) : ℝ) * (certQ : ℝ) * (4 * (N' : ℝ) ^ 3) -
          1000 * (lossHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
            (4 * (i' ^ 3 + j' ^ 3))
            (bestSlopeHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
              (4 * (i' ^ 3 + j' ^ 3)) P
              (candsHigh (4 * N' ^ 3) ((i' + 1) ^ 4 - i' ^ 4 + ((j' + 1) ^ 4 - j' ^ 4))
                (4 * (i' ^ 3 + j' ^ 3)) P)) : ℝ)) /
          ((N' : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (4 * (N' : ℝ) ^ 3)),
        fun _ ↦ by push_cast; ring⟩
    · exact ⟨0, 0, fun _ ↦ by simp⟩
  induction depth generalizing N i j with
  | zero => exact hleaf N i j
  | succ d ih =>
    unfold quadSignedReal
    split_ifs
    · have h00 := ih (2 * N) (2 * i) (2 * j)
      have h10 := ih (2 * N) (2 * i + 1) (2 * j)
      have h01 := ih (2 * N) (2 * i) (2 * j + 1)
      have h11 := ih (2 * N) (2 * i + 1) (2 * j + 1)
      exact isAffine_add (isAffine_add (isAffine_add h00 h10) h01) h11
    · exact hleaf N i j

private theorem FReal_ge_endpoints {P T_P : ℕ} {u v a : ℝ}
    (_huv : u ≤ v) (ha : u ≤ a ∧ a ≤ v) :
    min (FReal P T_P u) (FReal P T_P v) ≤ FReal P T_P a := by
  have haff : ∃ c₁ c₀ : ℝ, ∀ x, FReal P T_P x = c₁ * x + c₀ := by
    unfold FReal
    have hs : ∃ c₁ c₀ : ℝ, ∀ x,
        (∑ j ∈ range certJmax, ∑ i ∈ range j, quadSignedReal 2 certN0 i j P x) = c₁ * x + c₀ :=
      isAffine_sum _ _ fun j _ ↦ isAffine_sum _ _ fun i _ ↦ quadSignedReal_affine ..
    have hi : ∃ c₁ c₀ : ℝ, ∀ x,
        ((∑ j ∈ range certN0, inv3RowReal j) +
          ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
        (2 * ((P : ℝ) / 1000) - x) / ((P : ℝ) / 1000) ^ 2 = c₁ * x + c₀ :=
      ⟨-((∑ j ∈ range certN0, inv3RowReal j) +
            ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) / ((P : ℝ) / 1000) ^ 2,
       ((∑ j ∈ range certN0, inv3RowReal j) +
            ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
            (2 * ((P : ℝ) / 1000)) / ((P : ℝ) / 1000) ^ 2,
       fun _ ↦ by ring⟩
    have ht : ∃ c₁ c₀ : ℝ, ∀ x,
        (certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
          (5 * ((P : ℝ) / 1000) - 2 * x) / (3 * ((P : ℝ) / 1000)) -
          (certErrRat : ℝ) / 100000 = c₁ * x + c₀ :=
      ⟨-(2 * ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS))) /
          (3 * ((P : ℝ) / 1000)),
       ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS)) *
          (5 * ((P : ℝ) / 1000)) / (3 * ((P : ℝ) / 1000)) - (certErrRat : ℝ) / 100000,
       fun _ ↦ by ring⟩
    exact isAffine_add (isAffine_add hi hs) ht
  obtain ⟨c₁, c₀, h⟩ := haff
  rw [h u, h v, h a]
  rcases le_total 0 c₁ with hc | hc
  · exact (min_le_left _ _).trans (by nlinarith [ha.1])
  · exact (min_le_right _ _).trans (by nlinarith [ha.2])

private theorem nat_floor_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact_mod_cast Nat.div_mul_le_self a b

private theorem nat_ceil_div_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hd := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm]; omega
  exact_mod_cast h1

private theorem evalLeaf_sound' {N i j P B : ℕ} (hN : 1 ≤ N) (hij : i < j) (hjN : j < N)
    (hB : B ≤ 1000) :
    ((evalLeaf N i j P B).1 : ℝ) ≤ (certS : ℝ) * leafInvReal N i j ∧
    ((evalLeaf N i j P B).2.1 : ℝ) - ((evalLeaf N i j P B).2.2 : ℝ) ≤
      (certS : ℝ) * leafSignedReal N i j P ((B : ℝ) / 1000) := by
  let D := 4 * N ^ 3
  let Cx := (i + 1) ^ 4 - i ^ 4
  let Cy := (j + 1) ^ 4 - j ^ 4
  let U := Cx + Cy
  let L := 4 * (i ^ 3 + j ^ 3)
  let H := 4 * ((i + 1) ^ 3 + (j + 1) ^ 3)
  let den := N * N * 1000 * certQ * certQ * D
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hden_pos : 0 < den := by dsimp [den, D, certQ]; positivity
  have hCx_cast : (Cx : ℝ) = ((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4 := by
    dsimp [Cx]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]; push_cast; rfl
  have hCy_cast : (Cy : ℝ) = ((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4 := by
    dsimp [Cy]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]; push_cast; rfl
  have hCy_le_D : Cy ≤ D := by
    dsimp [Cy, D]
    zify [Nat.pow_le_pow_left (by omega : j ≤ j + 1) 4]
    have h1 : (j : ℤ) + 1 ≤ N := by exact_mod_cast hjN
    have h2 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
    have hpow : ((j : ℤ) + 1) ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by omega) h1 3
    nlinarith [sq_nonneg (j : ℤ)]
  constructor
  · unfold evalLeaf leafInvReal
    dsimp only
    have h1 := nat_floor_div_le (certS * D) (N * N * (D - Cy + Cx))
    refine h1.trans_eq ?_
    push_cast [Nat.cast_sub hCy_le_D]
    rw [hCx_cast, hCy_cast]
    dsimp [D]; push_cast; ring
  · unfold evalLeaf leafSignedReal
    dsimp only
    have hB_r : (1000 : ℝ) * ((B : ℝ) / 1000) = (B : ℝ) := by ring
    have hpair_bd (bp bn : ℕ) :
        ((if bp ≥ bn then (((bp - bn) * certS) / den, 0)
          else (0, ((bn - bp) * certS + den - 1) / den)).1 : ℝ) -
        ((if bp ≥ bn then (((bp - bn) * certS) / den, 0)
          else (0, ((bn - bp) * certS + den - 1) / den)).2 : ℝ) ≤
        (certS : ℝ) * (((bp : ℝ) - (bn : ℝ)) / (den : ℝ)) := by
      split_ifs with hge
      · simp only [Nat.cast_zero, sub_zero]
        refine (nat_floor_div_le ((bp - bn) * certS) den).trans_eq ?_
        push_cast [Nat.cast_sub hge]; ring
      · simp only [Nat.cast_zero, zero_sub]
        have hlt : bp ≤ bn := by omega
        have hc := nat_ceil_div_ge ((bn - bp) * certS) den hden_pos
        have hrhs : (certS : ℝ) * (((bp : ℝ) - (bn : ℝ)) / (den : ℝ)) =
            -((((bn - bp) * certS : ℕ) : ℝ) / (den : ℝ)) := by
          push_cast [Nat.cast_sub hlt]; ring
        rw [hrhs]; linarith
    by_cases hH : H ≤ D
    · simp only [show 4 * ((i + 1) ^ 3 + (j + 1) ^ 3) ≤ 4 * N ^ 3 from hH, ↓reduceIte]
      have hDU : U ≤ D := by
        have h1 : Cx ≤ 4 * (i + 1) ^ 3 := by
          dsimp [Cx]
          zify [Nat.pow_le_pow_left (by omega : i ≤ i + 1) 4]
          have : (0 : ℤ) ≤ i := Nat.cast_nonneg i; nlinarith [sq_nonneg (i : ℤ)]
        have h2 : Cy ≤ 4 * (j + 1) ^ 3 := by
          dsimp [Cy]
          zify [Nat.pow_le_pow_left (by omega : j ≤ j + 1) 4]
          have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; nlinarith [sq_nonneg (j : ℤ)]
        dsimp [U, H] at hH ⊢; omega
      unfold evalSlopeLow
      set qv := bestSlopeLow D U H P (candsLow D U H P)
      by_cases hq0 : qv = 0
      · simp [hq0]
      · simp only [ite_eq_right hq0]
        refine (hpair_bd _ _).trans_eq ?_
        push_cast
        rw [Nat.cast_sub (R := ℝ) hDU, Nat.cast_sub (R := ℝ) hB, hB_r]
        have hden_r : (den : ℝ) = (N : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (D : ℝ) := by
          dsimp [den]; push_cast; ring
        rw [hden_r]; dsimp [D, U, Cx, Cy, H]; push_cast; ring
    · simp only [show ¬ (4 * ((i + 1) ^ 3 + (j + 1) ^ 3) ≤ 4 * N ^ 3) from hH, ↓reduceIte]
      by_cases hL : L > D
      · simp only [show 4 * (i ^ 3 + j ^ 3) > 4 * N ^ 3 from hL, ↓reduceIte]
        have hUD : D ≤ U := by
          have h1 : 4 * i ^ 3 ≤ Cx := by
            dsimp [Cx]
            zify [Nat.pow_le_pow_left (by omega : i ≤ i + 1) 4]
            have : (0 : ℤ) ≤ i := Nat.cast_nonneg i; nlinarith [sq_nonneg (i : ℤ)]
          have h2 : 4 * j ^ 3 ≤ Cy := by
            dsimp [Cy]
            zify [Nat.pow_le_pow_left (by omega : j ≤ j + 1) 4]
            have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; nlinarith [sq_nonneg (j : ℤ)]
          dsimp [U, L] at hL ⊢; omega
        unfold evalSlopeHigh
        set qv := bestSlopeHigh D U L P (candsHigh D U L P)
        by_cases hq0 : qv = 0
        · simp [hq0]
        · simp only [ite_eq_right hq0]
          refine (hpair_bd _ _).trans_eq ?_
          push_cast
          rw [Nat.cast_sub (R := ℝ) hUD, Nat.cast_sub (R := ℝ) hB, hB_r]
          have hden_r : (den : ℝ) = (N : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (D : ℝ) := by
            dsimp [den]; push_cast; ring
          rw [hden_r]; dsimp [D, U, Cx, Cy, L]; push_cast; ring
      · simp only [show ¬ (4 * (i ^ 3 + j ^ 3) > 4 * N ^ 3) from hL, ↓reduceIte]
        simp

/-! ## Section 3: Geometric strip tail constants (`q = 99 / 100`, `M = 1200`) -/

private def tailQ : ℝ := 99 / 100
private def tailR : ℝ := tailQ ^ 3
private def tailH : ℝ := 2 / 25
private def tailY0 : ℝ := 23 / 25
private def tailM : ℕ := 1200
private def tailA1 : ℝ := 2 * (1 + tailR + tailR ^ 2) / (3 * (1 + tailR))
private def tailA2 : ℝ := (1 + tailR ^ 2) / 6

private def tailGeomFin : ℝ :=
  (1 - tailR) * (
    (1 - tailQ ^ tailM) / (1 - tailQ) +
    (2 / 3) * tailA1 * tailH * (1 - tailQ ^ (4 * tailM)) / (1 - tailQ ^ 4) -
    (2 / 3) * tailA2 * tailH ^ 2 * (1 - tailQ ^ (7 * tailM)) / (1 - tailQ ^ 7))

private theorem tailQ_pow_1200_le : tailQ ^ tailM ≤ 6 / 1000000 := by
  have h50 : tailQ ^ 50 ≤ 60501 / 100000 := by unfold tailQ; norm_num
  have h1200 : tailQ ^ tailM = (tailQ ^ 50) ^ 24 := by unfold tailM; rw [← pow_mul]
  rw [h1200]
  calc (tailQ ^ 50) ^ 24 ≤ (60501 / 100000 : ℝ) ^ 24 :=
        pow_le_pow_left₀ (by unfold tailQ; positivity) h50 24
    _ ≤ 6 / 1000000 := by norm_num

private theorem tailGeomFin_ge : (certGrat : ℝ) / 100000 ≤ tailGeomFin := by
  unfold certGrat tailGeomFin tailA1 tailA2 tailR tailQ tailH tailM
  have h1 := tailQ_pow_1200_le
  unfold tailQ tailM at h1
  have h4 : ((99 / 100 : ℝ) ^ (4 * 1200)) ≤ 6 / 1000000 := by
    rw [show 4 * 1200 = 1200 * 4 by decide, pow_mul]
    calc ((99 / 100 : ℝ) ^ 1200) ^ 4 ≤ (6 / 1000000 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ 6 / 1000000 := by norm_num
  have h7 : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ (7 * 1200) := by positivity
  have hstep (x1 x4 x7 : ℝ) (hx1 : x1 ≤ 6 / 1000000) (hx4 : x4 ≤ 6 / 1000000) (hx7 : 0 ≤ x7) :
      (300908 : ℝ) / 100000 ≤
        (1 - (99 / 100 : ℝ) ^ 3) *
          ((1 - x1) / (1 - 99 / 100) +
            2 / 3 * (2 * (1 + (99 / 100 : ℝ) ^ 3 + ((99 / 100 : ℝ) ^ 3) ^ 2) /
                (3 * (1 + (99 / 100 : ℝ) ^ 3))) * (2 / 25) * (1 - x4) /
              (1 - (99 / 100 : ℝ) ^ 4) -
            2 / 3 * ((1 + ((99 / 100 : ℝ) ^ 3) ^ 2) / 6) * (2 / 25) ^ 2 * (1 - x7) /
              (1 - (99 / 100 : ℝ) ^ 7)) := by
    have hnum : (300908 : ℝ) / 100000 ≤
        (1 - (99 / 100 : ℝ) ^ 3) *
          ((1 - 6 / 1000000) / (1 - 99 / 100) +
            2 / 3 * (2 * (1 + (99 / 100 : ℝ) ^ 3 + ((99 / 100 : ℝ) ^ 3) ^ 2) /
                (3 * (1 + (99 / 100 : ℝ) ^ 3))) * (2 / 25) * (1 - 6 / 1000000) /
              (1 - (99 / 100 : ℝ) ^ 4) -
            2 / 3 * ((1 + ((99 / 100 : ℝ) ^ 3) ^ 2) / 6) * (2 / 25) ^ 2 * 1 /
              (1 - (99 / 100 : ℝ) ^ 7)) := by norm_num
    have hc1 : (0 : ℝ) ≤ (1 - (99 / 100 : ℝ) ^ 3) / (1 - 99 / 100) := by norm_num
    have hc4 : (0 : ℝ) ≤ (1 - (99 / 100 : ℝ) ^ 3) *
        (2 / 3 * (2 * (1 + (99 / 100 : ℝ) ^ 3 + ((99 / 100 : ℝ) ^ 3) ^ 2) /
            (3 * (1 + (99 / 100 : ℝ) ^ 3))) * (2 / 25) / (1 - (99 / 100 : ℝ) ^ 4)) := by norm_num
    have hc7 : (0 : ℝ) ≤ (1 - (99 / 100 : ℝ) ^ 3) *
        (2 / 3 * ((1 + ((99 / 100 : ℝ) ^ 3) ^ 2) / 6) * (2 / 25) ^ 2 /
          (1 - (99 / 100 : ℝ) ^ 7)) := by norm_num
    have h1' := mul_le_mul_of_nonneg_left (sub_le_sub_left hx1 (1 : ℝ)) hc1
    have h4' := mul_le_mul_of_nonneg_left (sub_le_sub_left hx4 (1 : ℝ)) hc4
    have h7' := mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) hx7) hc7
    have hlin (y1 y4 y7 : ℝ) : ((1 - (99 / 100 : ℝ) ^ 3) / (1 - 99 / 100)) * y1 +
        ((1 - (99 / 100 : ℝ) ^ 3) * (2 / 3 * (2 * (1 + (99 / 100 : ℝ) ^ 3 + ((99 / 100 : ℝ) ^ 3) ^ 2) /
            (3 * (1 + (99 / 100 : ℝ) ^ 3))) * (2 / 25) / (1 - (99 / 100 : ℝ) ^ 4))) * y4 -
        ((1 - (99 / 100 : ℝ) ^ 3) * (2 / 3 * ((1 + ((99 / 100 : ℝ) ^ 3) ^ 2) / 6) * (2 / 25) ^ 2 /
            (1 - (99 / 100 : ℝ) ^ 7))) * y7 =
        (1 - (99 / 100 : ℝ) ^ 3) *
          (y1 / (1 - 99 / 100) +
            2 / 3 * (2 * (1 + (99 / 100 : ℝ) ^ 3 + ((99 / 100 : ℝ) ^ 3) ^ 2) /
                (3 * (1 + (99 / 100 : ℝ) ^ 3))) * (2 / 25) * y4 /
              (1 - (99 / 100 : ℝ) ^ 4) -
            2 / 3 * ((1 + ((99 / 100 : ℝ) ^ 3) ^ 2) / 6) * (2 / 25) ^ 2 * y7 /
              (1 - (99 / 100 : ℝ) ^ 7)) := by ring
    have hlin_l := hlin (1 - 6 / 1000000) (1 - 6 / 1000000) 1
    have hlin_r := hlin (1 - x1) (1 - x4) (1 - x7)
    linarith only [hnum, h1', h4', h7', hlin_l, hlin_r]
  have : ((300908 : ℕ) : ℝ) / 100000 = 300908 / 100000 := by norm_num
  rw [this]
  exact hstep _ _ _ h1 h4 h7

private theorem tail_err_le :
    (1 / tailY0 - 1) + (1 - tailR) ^ 2 * tailH ^ 2 / (tailY0 ^ 3 * (1 - tailQ ^ 6)) +
    9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8 * (1 - tailQ ^ 9)) ≤
    (certErrRat : ℝ) / 100000 := by
  unfold tailY0 tailR tailQ tailH certErrRat
  norm_num

private theorem tail_TP1_le :
    ((214997582 : ℝ) / certS) ^ 3 ≤
    4 * tailH / (9 * (1 + tailR) ^ 2 * ((960 : ℝ) / 1000) ^ 2) := by
  unfold certS tailH tailR tailQ; norm_num

private theorem tail_TP2_le :
    ((213370763 : ℝ) / certS) ^ 3 ≤
    4 * tailH / (9 * (1 + tailR) ^ 2 * ((971 : ℝ) / 1000) ^ 2) := by
  unfold certS tailH tailR tailQ; norm_num

private theorem liminf_lt_1129_aux :
    (15 / (4 * (11289 / 10000 : ℝ) ^ 3) + 4 / 10000 : ℝ) < (certTarget : ℝ) / certS := by
  norm_num [certTarget, certS]

/-! ## Section 4: Shifted enumeration, triple harmonic upper bound, and linear lifting -/

/-- Exact `certVal` soundness against `FReal`. -/
private theorem evalQuad_sound {depth N i j P B : ℕ}
    (hN : 1 ≤ N) (hij : i < j) (hjN : j < N) (hB : B ≤ 1000) :
    ((evalQuad depth N i j P B).1 : ℝ) ≤ (certS : ℝ) * quadInvReal depth N i j ∧
    ((evalQuad depth N i j P B).2.1 : ℝ) - ((evalQuad depth N i j P B).2.2 : ℝ) ≤
      (certS : ℝ) * quadSignedReal depth N i j P ((B : ℝ) / 1000) := by
  induction depth generalizing N i j with
  | zero => exact evalLeaf_sound' hN hij hjN hB
  | succ d ih =>
    unfold evalQuad quadInvReal quadSignedReal
    split_ifs
    · have h2N : 1 ≤ 2 * N := by omega
      have h00 := ih h2N (show 2 * i < 2 * j by omega) (show 2 * j < 2 * N by omega)
      have h10 := ih h2N (show 2 * i + 1 < 2 * j by omega) (show 2 * j < 2 * N by omega)
      have h01 := ih h2N (show 2 * i < 2 * j + 1 by omega) (show 2 * j + 1 < 2 * N by omega)
      have h11 := ih h2N (show 2 * i + 1 < 2 * j + 1 by omega) (show 2 * j + 1 < 2 * N by omega)
      unfold add3; dsimp only; push_cast
      exact ⟨by linarith [h00.1, h10.1, h01.1, h11.1],
             by linarith [h00.2, h10.2, h01.2, h11.2]⟩
    · exact evalLeaf_sound' hN hij hjN hB

private theorem certVal_sound {P B T_P : ℕ} (hP1 : 1 ≤ P) (hB : B ≤ 1000)
    (h2PB : B ≤ 2 * P) (h5P2B : 2 * B ≤ 5 * P) :
    ((certVal P B T_P).1 : ℝ) - ((certVal P B T_P).2 : ℝ) ≤
      (certS : ℝ) * FReal P T_P ((B : ℝ) / 1000) := by
  unfold certVal FReal
  dsimp only
  have hinv3 : ((sumBin inv3Row 6 0 certN0 : ℕ) : ℝ) ≤
      (certS : ℝ) * ∑ j ∈ range certN0, inv3RowReal j := by
    rw [sumBin_eq _ 6 0 certN0 (by decide), zero_add, show Ico 0 certN0 = range certN0 by
      ext x; simp]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hjN : j < certN0 := mem_range.mp hj
    unfold inv3Row inv3RowReal
    dsimp only
    rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add]
    have hoff : ((sumBin (fun i ↦ let D0 := 4 * certN0 ^ 3; let Cy := (j + 1) ^ 4 - j ^ 4;
        let Cx := (i + 1) ^ 4 - i ^ 4; (certS * D0) / (certN0 * certN0 * (D0 + Cy - Cx))) 6 0 j : ℕ) : ℝ) ≤
        (certS : ℝ) * ∑ i ∈ range j,
          (4 * (certN0 : ℝ) ^ 3) / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4))) := by
      rw [sumBin_eq _ 6 0 j (by dsimp [certN0] at hjN; omega),
        zero_add, show Ico 0 j = range j by ext x; simp]
      push_cast; rw [mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      have hij : i < j := mem_range.mp hi
      have hCx_le_Cy : (i + 1) ^ 4 - i ^ 4 ≤ (j + 1) ^ 4 - j ^ 4 := by
        zify [Nat.pow_le_pow_left (by omega : i ≤ i + 1) 4,
              Nat.pow_le_pow_left (by omega : j ≤ j + 1) 4]
        have : (i : ℤ) ≤ j := by exact_mod_cast hij.le
        have : (0 : ℤ) ≤ i := Nat.cast_nonneg i
        nlinarith [sq_nonneg ((j : ℤ) - i), sq_nonneg (i : ℤ), sq_nonneg (j : ℤ)]
      refine (nat_floor_div_le _ _).trans_eq ?_
      have hle_sub : (i + 1) ^ 4 - i ^ 4 ≤ 4 * certN0 ^ 3 + ((j + 1) ^ 4 - j ^ 4) := by omega
      push_cast [Nat.cast_sub hle_sub, Nat.cast_sub (Nat.pow_le_pow_left (by omega : i ≤ i + 1) 4),
        Nat.cast_sub (Nat.pow_le_pow_left (by omega : j ≤ j + 1) 4)]
      ring
    have hdiag3 : (((certS * (4 * (2 * certN0) ^ 3)) / ((2 * certN0) * (2 * certN0) *
          (4 * (2 * certN0) ^ 3 + ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4) -
            ((2 * j + 1) ^ 4 - (2 * j) ^ 4))) +
        (certS * (4 * (2 * certN0) ^ 3)) / (2 * (2 * certN0) * (2 * certN0) *
          (4 * (2 * certN0) ^ 3 + 2 * ((2 * j + 1) ^ 4 - (2 * j) ^ 4))) +
        (certS * (4 * (2 * certN0) ^ 3)) / (2 * (2 * certN0) * (2 * certN0) *
          (4 * (2 * certN0) ^ 3 + 2 * ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4))) : ℕ) : ℝ) ≤
        (certS : ℝ) * ((4 * (2 * (certN0 : ℝ)) ^ 3) / ((2 * (certN0 : ℝ)) ^ 2 *
          (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
            ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          (4 * (2 * (certN0 : ℝ)) ^ 3) / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          (4 * (2 * (certN0 : ℝ)) ^ 3) / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))) := by
      have hCx_le_Cy : (2 * j + 1) ^ 4 - (2 * j) ^ 4 ≤ (2 * j + 2) ^ 4 - (2 * j + 1) ^ 4 := by
        zify [Nat.pow_le_pow_left (by omega : 2 * j ≤ 2 * j + 1) 4,
              Nat.pow_le_pow_left (by omega : 2 * j + 1 ≤ 2 * j + 2) 4]
        have : (0 : ℤ) ≤ j := Nat.cast_nonneg j
        nlinarith [sq_nonneg (j : ℤ)]
      have hle_sub : (2 * j + 1) ^ 4 - (2 * j) ^ 4 ≤
          4 * (2 * certN0) ^ 3 + ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4) := by omega
      rw [Nat.cast_add, Nat.cast_add]
      have h1 : (((certS * (4 * (2 * certN0) ^ 3)) / ((2 * certN0) * (2 * certN0) *
            (4 * (2 * certN0) ^ 3 + ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4) -
              ((2 * j + 1) ^ 4 - (2 * j) ^ 4))) : ℕ) : ℝ) ≤
          (certS : ℝ) * ((4 * (2 * (certN0 : ℝ)) ^ 3) / ((2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
              ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4)))) := by
        refine (nat_floor_div_le _ _).trans_eq ?_
        push_cast [Nat.cast_sub hle_sub,
          Nat.cast_sub (Nat.pow_le_pow_left (by omega : 2 * j ≤ 2 * j + 1) 4),
          Nat.cast_sub (Nat.pow_le_pow_left (by omega : 2 * j + 1 ≤ 2 * j + 2) 4)]
        ring
      have h2 : (((certS * (4 * (2 * certN0) ^ 3)) / (2 * (2 * certN0) * (2 * certN0) *
            (4 * (2 * certN0) ^ 3 + 2 * ((2 * j + 1) ^ 4 - (2 * j) ^ 4))) : ℕ) : ℝ) ≤
          (certS : ℝ) * ((4 * (2 * (certN0 : ℝ)) ^ 3) / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4)))) := by
        refine (nat_floor_div_le _ _).trans_eq ?_
        push_cast [Nat.cast_sub (Nat.pow_le_pow_left (by omega : 2 * j ≤ 2 * j + 1) 4)]
        ring
      have h3 : (((certS * (4 * (2 * certN0) ^ 3)) / (2 * (2 * certN0) * (2 * certN0) *
            (4 * (2 * certN0) ^ 3 + 2 * ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4))) : ℕ) : ℝ) ≤
          (certS : ℝ) * ((4 * (2 * (certN0 : ℝ)) ^ 3) / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))) := by
        refine (nat_floor_div_le _ _).trans_eq ?_
        push_cast [Nat.cast_sub (Nat.pow_le_pow_left (by omega : 2 * j + 1 ≤ 2 * j + 2) 4)]
        ring
      linarith
    have hdiag1 : ((if j < certJmax then certS / (2 * certN0 * certN0) else 0 : ℕ) : ℝ) ≤
        (certS : ℝ) * (if j < certJmax then 1 / (2 * (certN0 : ℝ) ^ 2) else 0) := by
      split_ifs
      · refine (nat_floor_div_le certS (2 * certN0 * certN0)).trans_eq ?_; push_cast; ring
      · simp
    have h2_eq : 2 * (2 * certN0) * (2 * certN0) * (4 * (2 * certN0) ^ 3 + 2 * ((2 * j + 1) ^ 4 - (2 * j) ^ 4)) =
        2 * (2 * certN0) * (2 * certN0) * (4 * (2 * certN0) ^ 3) +
          2 * (2 * certN0) * (2 * certN0) * (2 * ((2 * j + 1) ^ 4 - (2 * j) ^ 4)) := mul_add ..
    have h3_eq : 2 * (2 * certN0) * (2 * certN0) * (4 * (2 * certN0) ^ 3 + 2 * ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4)) =
        2 * (2 * certN0) * (2 * certN0) * (4 * (2 * certN0) ^ 3) +
          2 * (2 * certN0) * (2 * certN0) * (2 * ((2 * j + 2) ^ 4 - (2 * j + 1) ^ 4)) := mul_add ..
    rw [h2_eq, h3_eq] at hdiag3
    dsimp only at hoff hdiag3 hdiag1 ⊢
    linarith
  let qrow (j : ℕ) := sumBin3 (fun i ↦ evalQuad 2 certN0 i j P B) 6 0 j
  have hqt := sumBin3_eq qrow 6 0 certJmax (by decide)
  rw [zero_add, show Ico 0 certJmax = range certJmax by ext x; simp] at hqt
  have hqt1 : ((sumBin3 qrow 6 0 certJmax).1 : ℝ) ≤
      (certS : ℝ) * ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j := by
    rw [hqt.1]; push_cast; rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hjM : j < certJmax := mem_range.mp hj
    have hr := sumBin3_eq (fun i ↦ evalQuad 2 certN0 i j P B) 6 0 j
      (by dsimp [certJmax] at hjM; omega)
    rw [zero_add, show Ico 0 j = range j by ext x; simp] at hr
    rw [hr.1]; push_cast; rw [mul_sum]
    exact sum_le_sum fun i hi ↦ (evalQuad_sound (by decide) (mem_range.mp hi)
      (by dsimp [certJmax, certN0] at hjM ⊢; omega) hB).1
  have hqt23 : ((sumBin3 qrow 6 0 certJmax).2.1 : ℝ) - ((sumBin3 qrow 6 0 certJmax).2.2 : ℝ) ≤
      (certS : ℝ) * ∑ j ∈ range certJmax, ∑ i ∈ range j,
        quadSignedReal 2 certN0 i j P ((B : ℝ) / 1000) := by
    rw [hqt.2.1, hqt.2.2]; push_cast; rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hjM : j < certJmax := mem_range.mp hj
    have hr := sumBin3_eq (fun i ↦ evalQuad 2 certN0 i j P B) 6 0 j
      (by dsimp [certJmax] at hjM; omega)
    rw [zero_add, show Ico 0 j = range j by ext x; simp] at hr
    rw [hr.2.1, hr.2.2]; push_cast; rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun i hi ↦ (evalQuad_sound (by decide) (mem_range.mp hi)
      (by dsimp [certJmax, certN0] at hjM ⊢; omega) hB).2
  have hinv_sc : (((sumBin inv3Row 6 0 certN0 + (sumBin3 qrow 6 0 certJmax).1) *
        (2 * P - B) * 1000) / (P * P) : ℕ) ≤
      (certS : ℝ) * (((∑ j ∈ range certN0, inv3RowReal j) +
        ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
        (2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2) := by
    refine (nat_floor_div_le _ _).trans ?_
    have hcoeff_nn : 0 ≤ (2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2 := by
      apply div_nonneg _ (sq_nonneg _)
      have : (B : ℝ) ≤ 2 * P := by exact_mod_cast h2PB
      linarith
    have heq : ((((sumBin inv3Row 6 0 certN0 + (sumBin3 qrow 6 0 certJmax).1) *
          (2 * P - B) * 1000 : ℕ) : ℝ) / ((P * P : ℕ) : ℝ)) =
        (((sumBin inv3Row 6 0 certN0 : ℕ) : ℝ) + ((sumBin3 qrow 6 0 certJmax).1 : ℝ)) *
        ((2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2) := by
      push_cast [Nat.cast_sub h2PB]
      have hPr : (P : ℝ) ≠ 0 := by positivity
      field_simp [hPr]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right (add_le_add hinv3 hqt1) hcoeff_nn
    have hrew : ((certS : ℝ) * ∑ j ∈ range certN0, inv3RowReal j +
          (certS : ℝ) * ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
          ((2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2) =
        (certS : ℝ) * (((∑ j ∈ range certN0, inv3RowReal j) +
          ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
          (2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2) := by ring
    linarith
  have htail_pos : ((certKrat * certGrat * T_P * (5 * P - 2 * B)) /
      (10000 * 100000 * 3 * P) : ℕ) ≤
      (certS : ℝ) * ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) *
        ((T_P : ℝ) / certS) * (5 * ((P : ℝ) / 1000) - 2 * ((B : ℝ) / 1000)) /
        (3 * ((P : ℝ) / 1000))) := by
    refine (nat_floor_div_le _ _).trans_eq ?_
    push_cast [Nat.cast_sub h5P2B]
    have hPr : (P : ℝ) ≠ 0 := by positivity
    have hSr : (certS : ℝ) ≠ 0 := by norm_num [certS]
    field_simp [hPr, hSr]; ring
  have htail_neg : (certErrRat : ℝ) / 100000 * (certS : ℝ) ≤
      (((certErrRat * certS + 100000 - 1) / 100000 : ℕ) : ℝ) := by
    have h := nat_ceil_div_ge (certErrRat * certS) 100000 (by decide)
    rw [show certErrRat * certS + 100000 - 1 = certErrRat * certS + 99999 by omega] at h ⊢
    push_cast at h
    linarith
  have hrew_all : ((certS : ℝ) *
      (((∑ j ∈ range certN0, inv3RowReal j) +
        ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
        (2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2 +
      ∑ j ∈ range certJmax, ∑ i ∈ range j, quadSignedReal 2 certN0 i j P ((B : ℝ) / 1000) +
      ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
        (5 * ((P : ℝ) / 1000) - 2 * ((B : ℝ) / 1000)) / (3 * ((P : ℝ) / 1000)) -
        (certErrRat : ℝ) / 100000))) =
      (certS : ℝ) * (((∑ j ∈ range certN0, inv3RowReal j) +
        ∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
        (2 * ((P : ℝ) / 1000) - (B : ℝ) / 1000) / ((P : ℝ) / 1000) ^ 2) +
      (certS : ℝ) * ∑ j ∈ range certJmax, ∑ i ∈ range j, quadSignedReal 2 certN0 i j P ((B : ℝ) / 1000) +
      (certS : ℝ) * ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
        (5 * ((P : ℝ) / 1000) - 2 * ((B : ℝ) / 1000)) / (3 * ((P : ℝ) / 1000))) -
      (certErrRat : ℝ) / 100000 * (certS : ℝ) := by ring
  simp only [Nat.cast_add, hrew_all]
  linarith [hinv_sc, hqt23, htail_pos, htail_neg]

private theorem FReal_gt_target {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (certTarget : ℝ) / certS < FReal 960 214997582 a ∨
    (certTarget : ℝ) / certS < FReal 971 213370763 a := by
  have hS : (0 : ℝ) < certS := by norm_num [certS]
  have chk (P B T_P : ℕ) (h : (certVal P B T_P).1 > certTarget + (certVal P B T_P).2)
      (hP1 : 1 ≤ P) (hB : B ≤ 1000) (h2PB : B ≤ 2 * P) (h5P2B : 2 * B ≤ 5 * P) :
      (certTarget : ℝ) / certS < FReal P T_P ((B : ℝ) / 1000) := by
    have h1 : (certTarget : ℝ) < ((certVal P B T_P).1 : ℝ) - ((certVal P B T_P).2 : ℝ) := by
      have : (certTarget : ℝ) + ((certVal P B T_P).2 : ℝ) < ((certVal P B T_P).1 : ℝ) := by
        exact_mod_cast h
      linarith
    have h2 := certVal_sound (T_P := T_P) hP1 hB h2PB h5P2B
    rw [div_lt_iff₀ hS]; linarith
  by_cases hmid : a ≤ 966 / 1000
  · left
    have h1 := chk 960 0 214997582 cert_e1 (by decide) (by decide) (by decide) (by decide)
    have h2 := chk 960 966 214997582 cert_e2 (by decide) (by decide) (by decide) (by decide)
    have hm := FReal_ge_endpoints (P := 960) (T_P := 214997582) (u := 0) (v := 966 / 1000)
      (by norm_num) ⟨ha0, hmid⟩
    simp only [Nat.cast_zero, zero_div] at h1
    simp only [Nat.cast_ofNat] at h2
    exact (lt_min h1 h2).trans_le hm
  · right
    have h1 := chk 971 966 213370763 cert_e3 (by decide) (by decide) (by decide) (by decide)
    have h2 := chk 971 1000 213370763 cert_e4 (by decide) (by decide) (by decide) (by decide)
    have hm := FReal_ge_endpoints (P := 971) (T_P := 213370763) (u := 966 / 1000) (v := 1)
      (by norm_num) ⟨(not_le.mp hmid).le, ha1⟩
    simp only [Nat.cast_ofNat] at h1 h2
    have h1000 : ((1000 : ℝ) / 1000) = 1 := by norm_num
    rw [h1000] at h2
    exact (lt_min h1 h2).trans_le hm

/-! ## Section 5: Discrete rank lifting, geometric tail, and main theorem -/

private theorem reciprocal_tangent {t M : ℝ} (ht : 0 < t) (hM : 0 < M) :
    (2 * M - t) / M ^ 2 ≤ 1 / t := by
  rw [div_le_div_iff₀ (pow_pos hM 2) ht]
  nlinarith [sq_nonneg (t - M)]

private theorem slice_partition {α β γ : ℚ} (hαβ : α ≤ β) (hβγ : β ≤ γ) (w : ℕ) :
    slice α γ w = slice α β w ∪ slice β γ w ∧ Disjoint (slice α β w) (slice β γ w) := by
  have hαβr : (α : ℝ) ≤ β := by exact_mod_cast hαβ
  have hβγr : (β : ℝ) ≤ γ := by exact_mod_cast hβγ
  have hwr : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  constructor
  · ext u
    simp only [slice, mem_union, mem_filter]
    constructor
    · rintro ⟨hm, h1, h2⟩
      by_cases hle : (u : ℝ) ≤ (β : ℝ) * w
      · exact Or.inl ⟨hm, h1, hle⟩
      · exact Or.inr ⟨hm, not_le.mp hle, h2⟩
    · rintro (⟨hm, h1, h2⟩ | ⟨hm, h1, h2⟩)
      · exact ⟨hm, h1, h2.trans (mul_le_mul_of_nonneg_right hβγr hwr)⟩
      · exact ⟨hm, (mul_le_mul_of_nonneg_right hαβr hwr).trans_lt h1, h2⟩
  · rw [disjoint_left]
    intro u h1 h2
    exact (mem_filter.mp h2).2.1.not_ge (mem_filter.mp h1).2.2

private theorem slice_card_le_w {α β : ℚ} {w : ℕ} : (slice α β w).card ≤ w := by
  calc (slice α β w).card ≤ (Icc 1 w).card := card_filter_le ..
    _ = w := by simp [Nat.card_Icc]

private theorem sum_inv_sq_Icc_le_two (W₀ R : ℕ) :
    ∑ w ∈ Icc W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos W₀ with rfl | hW₀
  · have hsub : Icc 0 R ⊆ insert 0 (Icc 1 R) := fun x hx ↦ by
      simp only [mem_Icc, mem_insert] at hx ⊢; omega
    calc ∑ w ∈ Icc 0 R, (1 : ℝ) / (w : ℝ) ^ 2
        ≤ ∑ w ∈ insert 0 (Icc 1 R), (1 : ℝ) / (w : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ w ∈ Icc 1 R, (1 : ℝ) / (w : ℝ) ^ 2 := by rw [sum_insert (by simp)]; simp
      _ ≤ 2 := sum_inv_sq_le_two
  · have hsub : Icc W₀ R ⊆ Icc 1 R := fun x hx ↦ by
      simp only [mem_Icc] at hx ⊢; omega
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans sum_inv_sq_le_two

private theorem slice_card_shift {α β : ℚ} {W₀ : ℕ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (hW₀ : 1 ≤ W₀) :
    ∀ R : ℕ, W₀ ≤ R →
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ((slice α β w).card : ℝ)) -
       ((β : ℝ) - α) * ∑ w ∈ Icc W₀ R, (1 : ℝ) / w| ≤ 4 := by
  intro R _
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ w ∈ Icc W₀ R, |(1 / (w : ℝ) ^ 2) * ((slice α β w).card : ℝ) - ((β : ℝ) - α) * (1 / w)|
      ≤ ∑ w ∈ Icc W₀ R, 2 / (w : ℝ) ^ 2 := by
        refine sum_le_sum fun w hw ↦ ?_
        have hw1 : 1 ≤ w := hW₀.trans (mem_Icc.mp hw).1
        have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
        have he := slice_card_err hα hαβ hβ hw1
        have hfac : (1 / (w : ℝ) ^ 2) * ((slice α β w).card : ℝ) - ((β : ℝ) - α) * (1 / w) =
            (1 / (w : ℝ) ^ 2) * (((slice α β w).card : ℝ) - ((β : ℝ) - α) * w) := by
          field_simp [hwp.ne']
        rw [hfac, abs_mul, abs_of_pos (by positivity)]
        calc (1 / (w : ℝ) ^ 2) * |((slice α β w).card : ℝ) - ((β : ℝ) - α) * w|
            ≤ (1 / (w : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left he (by positivity)
          _ = 2 / (w : ℝ) ^ 2 := by ring
    _ = 2 * ∑ w ∈ Icc W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 := by rw [mul_sum]; congr 1; ext; ring
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two W₀ R) (by norm_num)
    _ = 4 := by norm_num

private theorem slice_card_g_shift {α β : ℚ} {g : ℕ → ℝ} {W₀ : ℕ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (hW₀ : 1 ≤ W₀)
    (hg : ∀ w : ℕ, 1 ≤ w → 0 ≤ g w ∧ g w ≤ (w : ℝ) ^ 3) :
    ∀ R : ℕ, W₀ ≤ R →
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ((slice α β w).card : ℝ) * (g w / (w : ℝ) ^ 3)) -
       ((β : ℝ) - α) * ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4| ≤ 4 := by
  intro R _
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ w ∈ Icc W₀ R,
        |(1 / (w : ℝ) ^ 2) * ((slice α β w).card : ℝ) * (g w / (w : ℝ) ^ 3) -
          ((β : ℝ) - α) * (g w / (w : ℝ) ^ 4)|
      ≤ ∑ w ∈ Icc W₀ R, 2 / (w : ℝ) ^ 2 := by
        refine sum_le_sum fun w hw ↦ ?_
        have hw1 : 1 ≤ w := hW₀.trans (mem_Icc.mp hw).1
        have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
        have hgw := hg w hw1
        have hr0 : 0 ≤ g w / (w : ℝ) ^ 3 := div_nonneg hgw.1 (by positivity)
        have hr1 : g w / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hgw.2
        have he := slice_card_err hα hαβ hβ hw1
        have hfac : (1 / (w : ℝ) ^ 2) * ((slice α β w).card : ℝ) * (g w / (w : ℝ) ^ 3) -
            ((β : ℝ) - α) * (g w / (w : ℝ) ^ 4) =
            (g w / (w : ℝ) ^ 3) * (1 / (w : ℝ) ^ 2) *
              (((slice α β w).card : ℝ) - ((β : ℝ) - α) * w) := by
          field_simp [hwp.ne']
        rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg hr0 (by positivity))]
        calc (g w / (w : ℝ) ^ 3) * (1 / (w : ℝ) ^ 2) *
              |((slice α β w).card : ℝ) - ((β : ℝ) - α) * w|
            ≤ 1 * (1 / (w : ℝ) ^ 2) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hr1 (by positivity)) he (abs_nonneg _)
                (by positivity)
          _ = 2 / (w : ℝ) ^ 2 := by ring
    _ = 2 * ∑ w ∈ Icc W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 := by rw [mul_sum]; congr 1; ext; ring
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two W₀ R) (by norm_num)
    _ = 4 := by norm_num

private theorem rect_shift_all {xa xb ya yb : ℚ} {g : ℕ → ℝ} {W₀ : ℕ}
    (hxa : 0 ≤ xa) (hxab : xa < xb) (hxb : xb ≤ 1)
    (hya : 0 ≤ ya) (hyab : ya < yb) (hyb : yb ≤ 1) (hW₀ : 1 ≤ W₀)
    (hg : ∀ u : ℕ, 1 ≤ u → 0 ≤ g u ∧ g u ≤ (u : ℝ) ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, W₀ ≤ R →
      let dx : ℝ := (xb : ℝ) - xa
      let dy : ℝ := (yb : ℝ) - ya
      let Cx : ℝ := ((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * dx)
      let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
      let H := ∑ w ∈ Icc W₀ R, (1 : ℝ) / w
      let G := ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ((slice ya yb w).card : ℝ)) - dx * dy * H| ≤ C ∧
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ((slice ya yb w).card : ℝ) * (g w / (w : ℝ) ^ 3)) - dx * dy * G| ≤ C ∧
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
          ∑ u ∈ slice xa xb w, g u / (w : ℝ) ^ 3) - dx * dy * Cx * G| ≤ C ∧
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ∑ v ∈ slice ya yb w, g v / (w : ℝ) ^ 3) - dx * dy * Cy * G| ≤ C := by
  obtain ⟨Cx_c, hCx_c, hwx⟩ := slice_weighted_shift hxa hxab hxb hW₀ hg
  obtain ⟨Cy_c, hCy_c, hwy⟩ := slice_weighted_shift hya hyab hyb hW₀ hg
  refine ⟨8 + Cx_c + Cy_c, by linarith, ?_⟩
  intro R hR
  dsimp only
  have hdx : (0 : ℝ) < (xb : ℝ) - xa := by exact_mod_cast (sub_pos.mpr hxab)
  have hdy : (0 : ℝ) < (yb : ℝ) - ya := by exact_mod_cast (sub_pos.mpr hyab)
  have hdx1 : (xb : ℝ) - xa ≤ 1 := by
    have : (0 : ℝ) ≤ xa := by exact_mod_cast hxa
    have : (xb : ℝ) ≤ 1 := by exact_mod_cast hxb
    linarith
  have hdy1 : (yb : ℝ) - ya ≤ 1 := by
    have : (0 : ℝ) ≤ ya := by exact_mod_cast hya
    have : (yb : ℝ) ≤ 1 := by exact_mod_cast hyb
    linarith
  have hprod_err (w : ℕ) (hw : 1 ≤ w) :
      |((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
        ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (w : ℝ) ^ 2| ≤ 4 * w := by
    have hex := slice_card_err hxa hxab.le hxb hw
    have hey := slice_card_err hya hyab.le hyb hw
    have hsy : ((slice ya yb w).card : ℝ) ≤ w := by exact_mod_cast slice_card_le_w
    have hsy0 : (0 : ℝ) ≤ (slice ya yb w).card := Nat.cast_nonneg _
    have hwr : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have hsplit : ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
        ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (w : ℝ) ^ 2 =
        (((slice xa xb w).card : ℝ) - ((xb : ℝ) - xa) * w) * ((slice ya yb w).card : ℝ) +
        (((xb : ℝ) - xa) * w) * (((slice ya yb w).card : ℝ) - ((yb : ℝ) - ya) * w) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hsy0, abs_of_nonneg (mul_nonneg hdx.le hwr)]
    have hb1 : |((slice xa xb w).card : ℝ) - ((xb : ℝ) - xa) * w| * ((slice ya yb w).card : ℝ) ≤
        2 * ((slice ya yb w).card : ℝ) := mul_le_mul_of_nonneg_right hex hsy0
    have hb2 : ((xb : ℝ) - xa) * w * |((slice ya yb w).card : ℝ) - ((yb : ℝ) - ya) * w| ≤
        ((xb : ℝ) - xa) * w * 2 := mul_le_mul_of_nonneg_left hey (mul_nonneg hdx.le hwr)
    have hb3 : ((xb : ℝ) - xa) * w * 2 ≤ 2 * w := by nlinarith
    linarith
  have h1 : |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
      ((slice ya yb w).card : ℝ)) - ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * ∑ w ∈ Icc W₀ R, (1 : ℝ) / w| ≤ 8 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ w ∈ Icc W₀ R, 4 / (w : ℝ) ^ 2 := by
          refine sum_le_sum fun w hw ↦ ?_
          have hw1 : 1 ≤ w := hW₀.trans (mem_Icc.mp hw).1
          have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
          have hfac : (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
              ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (1 / w) =
              (1 / (w : ℝ) ^ 3) * (((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
                ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (w : ℝ) ^ 2) := by field_simp [hwp.ne']
          rw [hfac, abs_mul, abs_of_pos (by positivity)]
          calc (1 / (w : ℝ) ^ 3) * |((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
                ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (w : ℝ) ^ 2|
              ≤ (1 / (w : ℝ) ^ 3) * (4 * w) := mul_le_mul_of_nonneg_left (hprod_err w hw1) (by positivity)
            _ = 4 / (w : ℝ) ^ 2 := by field_simp [hwp.ne']
      _ = 4 * ∑ w ∈ Icc W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 := by rw [mul_sum]; congr 1; ext; ring
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two W₀ R) (by norm_num)
      _ = 8 := by norm_num
  have h2 : |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
      ((slice ya yb w).card : ℝ) * (g w / (w : ℝ) ^ 3)) -
      ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4| ≤ 8 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ w ∈ Icc W₀ R, 4 / (w : ℝ) ^ 2 := by
          refine sum_le_sum fun w hw ↦ ?_
          have hw1 : 1 ≤ w := hW₀.trans (mem_Icc.mp hw).1
          have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
          have hgw := hg w hw1
          have hr0 : 0 ≤ g w / (w : ℝ) ^ 3 := div_nonneg hgw.1 (by positivity)
          have hr1 : g w / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hgw.2
          have hfac : (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) *
              (g w / (w : ℝ) ^ 3) - ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (g w / (w : ℝ) ^ 4) =
              (g w / (w : ℝ) ^ 3) * (1 / (w : ℝ) ^ 3) *
                (((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
                  ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (w : ℝ) ^ 2) := by field_simp [hwp.ne']
          rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg hr0 (by positivity))]
          calc (g w / (w : ℝ) ^ 3) * (1 / (w : ℝ) ^ 3) *
                |((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) -
                  ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (w : ℝ) ^ 2|
              ≤ 1 * (1 / (w : ℝ) ^ 3) * (4 * w) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hr1 (by positivity)) (hprod_err w hw1)
                  (abs_nonneg _) (by positivity)
            _ = 4 / (w : ℝ) ^ 2 := by field_simp [hwp.ne']
      _ = 4 * ∑ w ∈ Icc W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 := by rw [mul_sum]; congr 1; ext; ring
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two W₀ R) (by norm_num)
      _ = 8 := by norm_num
  have hcross (a₁ b₁ a₂ b₂ : ℚ) (ha₁ : 0 ≤ a₁) (h12 : a₁ < b₁) (hb₁ : b₁ ≤ 1)
      (Cw : ℝ) (hCw : 0 ≤ Cw)
      (hw1 : |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) * ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) -
        (((b₂ : ℝ) ^ 4 - (a₂ : ℝ) ^ 4) / 4) * ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4| ≤ Cw) :
      |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice a₁ b₁ w).card : ℝ) *
        ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) -
       ((b₁ : ℝ) - a₁) * (((b₂ : ℝ) ^ 4 - (a₂ : ℝ) ^ 4) / 4) *
        ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4| ≤ 4 + Cw := by
    have hd : (0 : ℝ) < (b₁ : ℝ) - a₁ := by exact_mod_cast (sub_pos.mpr h12)
    have hd1 : (b₁ : ℝ) - a₁ ≤ 1 := by
      have : (0 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
      have : (b₁ : ℝ) ≤ 1 := by exact_mod_cast hb₁
      linarith
    have hstep1 : |(∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice a₁ b₁ w).card : ℝ) *
        ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) -
        ((b₁ : ℝ) - a₁) * ∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) *
          ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3| ≤ 4 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ w ∈ Icc W₀ R, 2 / (w : ℝ) ^ 2 := by
            refine sum_le_sum fun w hw ↦ ?_
            have hw' : 1 ≤ w := hW₀.trans (mem_Icc.mp hw).1
            have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
            have hs_nn : 0 ≤ ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3 :=
              sum_nonneg fun u hu ↦ div_nonneg (hg u (mem_Icc.mp (mem_filter.mp hu).1).1).1 (by positivity)
            have hs_le : ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3 ≤ w := by
              calc _ ≤ ∑ u ∈ slice a₂ b₂ w, (1 : ℝ) := by
                    refine sum_le_sum fun u hu ↦ ?_
                    have hm := mem_Icc.mp (mem_filter.mp hu).1
                    have h1 := (hg u hm.1).2
                    have h2 : (u : ℝ) ≤ w := by exact_mod_cast hm.2
                    exact (div_le_one (by positivity)).mpr
                      (h1.trans (pow_le_pow_left₀ (by positivity) h2 3))
                _ = ((slice a₂ b₂ w).card : ℝ) := by simp
                _ ≤ w := by exact_mod_cast slice_card_le_w
            have he := slice_card_err ha₁ h12.le hb₁ hw'
            have hfac : (1 / (w : ℝ) ^ 3) * ((slice a₁ b₁ w).card : ℝ) *
                (∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) -
                ((b₁ : ℝ) - a₁) * ((1 / (w : ℝ) ^ 2) * ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) =
                (1 / (w : ℝ) ^ 3) * (∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) *
                  (((slice a₁ b₁ w).card : ℝ) - ((b₁ : ℝ) - a₁) * w) := by field_simp [hwp.ne']
            rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hs_nn)]
            calc (1 / (w : ℝ) ^ 3) * (∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) *
                  |((slice a₁ b₁ w).card : ℝ) - ((b₁ : ℝ) - a₁) * w|
                ≤ (1 / (w : ℝ) ^ 3) * w * 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hs_le (by positivity)) he (abs_nonneg _)
                    (by positivity)
              _ = 2 / (w : ℝ) ^ 2 := by field_simp [hwp.ne']
        _ = 2 * ∑ w ∈ Icc W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 := by rw [mul_sum]; congr 1; ext; ring
        _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two W₀ R) (by norm_num)
        _ = 4 := by norm_num
    have hstep2 : |((b₁ : ℝ) - a₁) * (∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) *
          ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3) -
        ((b₁ : ℝ) - a₁) * ((((b₂ : ℝ) ^ 4 - (a₂ : ℝ) ^ 4) / 4) *
          ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4)| ≤ Cw := by
      rw [← mul_sub, abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left hw1 hd.le).trans (by nlinarith)
    have htri := abs_sub_le
      (∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ((slice a₁ b₁ w).card : ℝ) *
        ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3)
      (((b₁ : ℝ) - a₁) * ∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 2) *
        ∑ u ∈ slice a₂ b₂ w, g u / (w : ℝ) ^ 3)
      (((b₁ : ℝ) - a₁) * ((((b₂ : ℝ) ^ 4 - (a₂ : ℝ) ^ 4) / 4) *
        ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4))
    have hassoc : ((b₁ : ℝ) - a₁) * ((((b₂ : ℝ) ^ 4 - (a₂ : ℝ) ^ 4) / 4) *
        ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4) =
        ((b₁ : ℝ) - a₁) * (((b₂ : ℝ) ^ 4 - (a₂ : ℝ) ^ 4) / 4) *
        ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4 := by ring
    rw [hassoc] at htri hstep2
    linarith [htri, hstep1, hstep2]
  have h3 := hcross ya yb xa xb hya hyab hyb Cx_c hCx_c (hwx R hR)
  have h4 := hcross xa xb ya yb hxa hxab hxb Cy_c hCy_c (hwy R hR)
  have h3eq : ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * ((xb : ℝ) - xa))) =
      ((yb : ℝ) - ya) * (((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / 4) := by field_simp [hdx.ne']
  have h4eq : ((xb : ℝ) - xa) * ((yb : ℝ) - ya) * (((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * ((yb : ℝ) - ya))) =
      ((xb : ℝ) - xa) * (((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / 4) := by field_simp [hdy.ne']
  rw [h3eq, h4eq]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem two_mul_sum_lt_add_diag (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hsym : ∀ u v, f u v = f v u) :
    2 * ∑ v ∈ S, ∑ u ∈ S.filter (· < v), f u v + ∑ v ∈ S, f v v =
      ∑ v ∈ S, ∑ u ∈ S, f u v := by
  have hsplit : ∑ v ∈ S, ∑ u ∈ S, f u v =
      (∑ v ∈ S, ∑ u ∈ S.filter (· < v), f u v) +
      (∑ v ∈ S, ∑ u ∈ S.filter (v < ·), f u v) +
      (∑ v ∈ S, f v v) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v hv ↦ ?_
    have h1 : S.filter (· < v) ∪ S.filter (v < ·) ∪ {v} = S := by
      ext u; simp only [mem_union, mem_filter, mem_singleton]
      constructor
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | rfl) <;> assumption
      · intro hu
        rcases lt_trichotomy u v with h | rfl | h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hu, h⟩)
    have hd1 : Disjoint (S.filter (· < v)) (S.filter (v < ·)) := by
      rw [disjoint_left]; intro u h1 h2; exact (mem_filter.mp h1).2.asymm (mem_filter.mp h2).2
    have hd2 : Disjoint (S.filter (· < v) ∪ S.filter (v < ·)) {v} := by
      rw [disjoint_right]; intro u hu; rw [mem_singleton.mp hu]
      simp only [mem_union, mem_filter]; omega
    conv_lhs => rw [← h1]
    rw [sum_union hd2, sum_union hd1, sum_singleton]
  have hswap : ∑ v ∈ S, ∑ u ∈ S.filter (v < ·), f u v =
      ∑ v ∈ S, ∑ u ∈ S.filter (· < v), f u v := by
    calc ∑ v ∈ S, ∑ u ∈ S.filter (v < ·), f u v
        = ∑ v ∈ S, ∑ u ∈ S, if v < u then f u v else 0 := by
          refine sum_congr rfl fun v _ ↦ by rw [sum_filter]
      _ = ∑ u ∈ S, ∑ v ∈ S, if v < u then f u v else 0 := sum_comm
      _ = ∑ u ∈ S, ∑ v ∈ S, if v < u then f v u else 0 := by
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by rw [hsym u v]
      _ = ∑ v ∈ S, ∑ u ∈ S.filter (· < v), f u v := by
          refine sum_congr rfl fun v _ ↦ by rw [sum_filter]
  linarith

private theorem rpow_neg_two_thirds_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 + (2 / 3 : ℝ) * u ≤ (1 - u) ^ (-(2 / 3 : ℝ)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hup
  · simp
  · let f (x : ℝ) := x ^ (-(2 / 3 : ℝ))
    let f' (x : ℝ) := -(2 / 3 : ℝ) * x ^ (-(5 / 3 : ℝ))
    have hlt : 1 - u < 1 := by linarith
    have hpos : 0 < 1 - u := by linarith
    have hcont : ContinuousOn f (Set.Icc (1 - u) 1) := fun x hx ↦
      (Real.hasDerivAt_rpow_const (Or.inl (hpos.trans_le hx.1).ne') (p := -(2 / 3 : ℝ))).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (1 - u) 1, HasDerivAt f (f' x) x := fun x hx ↦ by
      have h := Real.hasDerivAt_rpow_const (Or.inl (hpos.trans hx.1).ne') (p := -(2 / 3 : ℝ))
      convert h using 1; dsimp [f']; norm_num
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hcp : 0 < c := hpos.trans hc.1
    have hpow : (1 : ℝ) ≤ c ^ (-(5 / 3 : ℝ)) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (-(5 / 3 : ℝ)) := by simp
        _ ≤ c ^ (-(5 / 3 : ℝ)) := Real.rpow_le_rpow_of_nonpos hcp hc.2.le (by norm_num)
    have hf1 : f 1 = 1 := by simp [f]
    have hsub : 1 - (1 - u) = u := by ring
    rw [hf1, hsub] at hslope
    have heq : 1 - f (1 - u) = f' c * u := by rw [hslope, div_mul_cancel₀ _ hup.ne']
    dsimp [f, f'] at heq
    nlinarith


private theorem fin_sum_lb {ι : Type*} (W₀ : ℕ) (s : Finset ι) (L U : ι → ℕ → ℝ)
    (h : ∀ x ∈ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, W₀ ≤ R → L x R - C ≤ U x R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, W₀ ≤ R → (∑ x ∈ s, L x R) - C ≤ ∑ x ∈ s, U x R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | insert x t hx ih =>
    obtain ⟨Cx, hCx, hxR⟩ := h x (mem_insert_self x t)
    obtain ⟨Ct, hCt, htR⟩ := ih fun y hy ↦ h y (mem_insert_of_mem hy)
    exact ⟨Cx + Ct, add_nonneg hCx hCt, fun R hR ↦ by
      rw [sum_insert hx, sum_insert hx]; linarith [hxR R hR, htR R hR]⟩

private def tailYQ (j : ℕ) : ℚ := 1 - (2 / 25 : ℚ) * (99 / 100 : ℚ) ^ (3 * j)

private theorem tailYQ_cast (j : ℕ) : (tailYQ j : ℝ) = 1 - tailH * tailR ^ j := by
  dsimp [tailYQ, tailH, tailR, tailQ]; push_cast; rw [← pow_mul]

private theorem tailYQ_lt (j : ℕ) : tailYQ j < tailYQ (j + 1) := by
  dsimp [tailYQ]
  have hpos : (0 : ℚ) < (99 / 100 : ℚ) ^ (3 * j) := by positivity
  have hpow : (99 / 100 : ℚ) ^ (3 * (j + 1)) = (99 / 100 : ℚ) ^ (3 * j) * (99 / 100 : ℚ) ^ 3 := by
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, pow_add]
  rw [hpow]
  linarith

private theorem tailYQ_ge (j : ℕ) : (23 / 25 : ℚ) ≤ tailYQ j := by
  dsimp [tailYQ]
  have : (99 / 100 : ℚ) ^ (3 * j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private theorem tailYQ_lt1 (j : ℕ) : tailYQ j < 1 := by
  dsimp [tailYQ]
  have : (0 : ℚ) < (99 / 100 : ℚ) ^ (3 * j) := by positivity
  linarith

private lemma pow4_avg_le_cube {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b ^ 4 - a ^ 4) / (4 * (b - a)) ≤ b ^ 3 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [div_le_iff₀ (by linarith)]
  have hb0 : 0 ≤ b := ha.trans hab.le
  have hfac : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
  have hp1 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab.le 3
  have hp2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
  have hsum : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
    have hba2 : b ^ 2 * a ≤ b ^ 3 := by
      calc b ^ 2 * a ≤ b ^ 2 * b := mul_le_mul_of_nonneg_left hab.le (sq_nonneg b)
        _ = b ^ 3 := by ring
    have hba3 : b * a ^ 2 ≤ b ^ 3 := by
      calc b * a ^ 2 ≤ b * b ^ 2 := mul_le_mul_of_nonneg_left hp2 hb0
        _ = b ^ 3 := by ring
    linarith
  rw [hfac]
  calc (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)
      ≤ (b - a) * (4 * b ^ 3) := mul_le_mul_of_nonneg_left hsum hba.le
    _ = b ^ 3 * (4 * (b - a)) := by ring

private lemma cube_le_pow4_avg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 3 ≤ (b ^ 4 - a ^ 4) / (4 * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [le_div_iff₀ (by linarith)]
  have hb0 : 0 ≤ b := ha.trans hab.le
  have hfac : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
  have hp1 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab.le 3
  have hp2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
  have hsum : 4 * a ^ 3 ≤ b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
    have hba2 : a ^ 3 ≤ b ^ 2 * a := by
      calc a ^ 3 = a ^ 2 * a := by ring
        _ ≤ b ^ 2 * a := mul_le_mul_of_nonneg_right hp2 ha
    have hba3 : a ^ 3 ≤ b * a ^ 2 := by
      calc a ^ 3 = a * a ^ 2 := by ring
        _ ≤ b * a ^ 2 := mul_le_mul_of_nonneg_right hab.le (sq_nonneg a)
    linarith
  rw [hfac]
  calc a ^ 3 * (4 * (b - a)) = (b - a) * (4 * a ^ 3) := by ring
    _ ≤ (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) :=
        mul_le_mul_of_nonneg_left hsum hba.le

private theorem tail_geom_sum_le (P T_P : ℕ)
    (hP : P = 960 ∧ T_P = 214997582 ∨ P = 971 ∧ T_P = 213370763) :
    let p : ℝ := (P : ℝ) / 1000
    tailGeomFin * ((T_P : ℝ) / certS) ≤
      ∑ j ∈ range tailM,
        let tj := tailH * tailR ^ j
        let yj := 1 - tj
        let yj1 := 1 - tailR * tj
        let dyj := yj1 - yj
        let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
        dyj * (p * (1 - Cj)) ^ (-(2 / 3 : ℝ)) := by
  let p : ℝ := (P : ℝ) / 1000
  have hp_lo : 960 / 1000 ≤ p := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num [p]
  have hp : 0 < p := by linarith
  have hTP_nn : 0 ≤ (T_P : ℝ) / certS := by positivity
  have hTP_cube : ((T_P : ℝ) / certS) ^ 3 ≤
      4 * tailH / (9 * (1 + tailR) ^ 2 * p ^ 2) := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [p] using tail_TP1_le
    · simpa [p] using tail_TP2_le
  have hTP_le : (T_P : ℝ) / certS ≤
      (4 * tailH / (9 * (1 + tailR) ^ 2 * p ^ 2)) ^ (1 / 3 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ hTP_nn (by unfold tailH tailR tailQ; positivity) (by decide : 3 ≠ 0),
      ← Real.rpow_mul_natCast (by unfold tailH tailR tailQ; positivity)]
    norm_num
    exact hTP_cube
  have hr_val : 97 / 100 ≤ tailR ∧ tailR ≤ 98 / 100 := by unfold tailR tailQ; norm_num
  have h1mR_pos : 0 < 1 - tailR := by linarith
  have h1pR_pos : 0 < 1 + tailR := by linarith
  have hA1 : 98 / 100 ≤ tailA1 ∧ tailA1 ≤ 99 / 100 := by unfold tailA1 tailR tailQ; norm_num
  have hA2 : 32 / 100 ≤ tailA2 ∧ tailA2 ≤ 34 / 100 := by unfold tailA2 tailR tailQ; norm_num
  have hstep_j (j : ℕ) :
      (1 - tailR) * (tailQ ^ j + (2 / 3) * tailA1 * tailH * (tailQ ^ 4) ^ j -
        (2 / 3) * tailA2 * tailH ^ 2 * (tailQ ^ 7) ^ j) * ((T_P : ℝ) / certS) ≤
      (1 - tailR * (tailH * tailR ^ j) - (1 - tailH * tailR ^ j)) *
        (p * (1 - ((1 - tailR * (tailH * tailR ^ j)) ^ 4 - (1 - tailH * tailR ^ j) ^ 4) /
          (4 * (1 - tailR * (tailH * tailR ^ j) - (1 - tailH * tailR ^ j))))) ^ (-(2 / 3 : ℝ)) := by
    let tj : ℝ := tailH * tailR ^ j
    have htj_pos : 0 < tj := by dsimp [tj, tailH, tailR, tailQ]; positivity
    have htj_le : tj ≤ tailH := mul_le_of_le_one_right (by unfold tailH; norm_num)
      (pow_le_one₀ (by unfold tailR tailQ; positivity) (by unfold tailR tailQ; norm_num))
    have htj_h : tj ≤ 2 / 25 := by dsimp [tailH] at htj_le; exact htj_le
    let uj : ℝ := tailA1 * tj - tailA2 * tj ^ 2
    have huj_bd : 0 ≤ uj ∧ uj < 1 := by
      have h0 : tailA2 * tj ≤ tailA1 := by nlinarith [hA1.1, hA2.2, htj_h]
      have h1 : tailA1 * tj < 1 := by nlinarith [hA1.2, htj_h]
      have h2 : 0 ≤ tailA2 * tj ^ 2 := by nlinarith [hA2.1, sq_nonneg tj]
      dsimp [uj]; constructor
      · calc (0 : ℝ) ≤ (tailA1 - tailA2 * tj) * tj := mul_nonneg (by linarith) htj_pos.le
          _ = tailA1 * tj - tailA2 * tj ^ 2 := by ring
      · linarith
    have hdy_eq : 1 - tailR * tj - (1 - tj) = (1 - tailR) * tj := by ring
    have h1mCj : 1 - ((1 - tailR * tj) ^ 4 - (1 - tj) ^ 4) /
        (4 * (1 - tailR * tj - (1 - tj))) =
        (3 / 2) * (1 + tailR) * tj * (1 - uj) := by
      rw [hdy_eq]
      dsimp [uj, tailA1, tailA2]
      field_simp [h1mR_pos.ne', h1pR_pos.ne', htj_pos.ne']
      ring
    rw [h1mCj, hdy_eq]
    have hbase_pos : 0 < p * ((3 / 2) * (1 + tailR)) := mul_pos hp (by linarith)
    have hsplit_pow : (p * ((3 / 2) * (1 + tailR) * tj * (1 - uj))) ^ (-(2 / 3 : ℝ)) =
        (p * ((3 / 2) * (1 + tailR))) ^ (-(2 / 3 : ℝ)) * tj ^ (-(2 / 3 : ℝ)) *
          (1 - uj) ^ (-(2 / 3 : ℝ)) := by
      rw [show p * ((3 / 2) * (1 + tailR) * tj * (1 - uj)) =
          (p * ((3 / 2) * (1 + tailR))) * tj * (1 - uj) by ring,
        Real.mul_rpow (mul_pos hbase_pos htj_pos).le (by linarith),
        Real.mul_rpow hbase_pos.le htj_pos.le]
    rw [hsplit_pow]
    have htj_13 : tj * tj ^ (-(2 / 3 : ℝ)) = tailH ^ (1 / 3 : ℝ) * tailQ ^ j := by
      calc tj * tj ^ (-(2 / 3 : ℝ)) = tj ^ (1 : ℝ) * tj ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
        _ = tj ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add htj_pos]; norm_num
        _ = tailH ^ (1 / 3 : ℝ) * (tailR ^ j) ^ (1 / 3 : ℝ) :=
            Real.mul_rpow (by unfold tailH; norm_num) (by unfold tailR tailQ; positivity)
        _ = tailH ^ (1 / 3 : ℝ) * tailQ ^ j := by
            congr 1; unfold tailR
            rw [← pow_mul, mul_comm 3 j, pow_mul,
              ← Real.rpow_natCast (tailQ ^ j) 3, ← Real.rpow_mul (by unfold tailQ; positivity)]
            norm_num
    have hcoeff_eq : (p * ((3 / 2) * (1 + tailR))) ^ (-(2 / 3 : ℝ)) * tailH ^ (1 / 3 : ℝ) =
        (4 * tailH / (9 * (1 + tailR) ^ 2 * p ^ 2)) ^ (1 / 3 : ℝ) := by
      have h1 : (p * ((3 / 2) * (1 + tailR))) ^ (-(2 / 3 : ℝ)) =
          ((p * ((3 / 2) * (1 + tailR))) ^ (-2 : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_mul hbase_pos.le]; norm_num
      rw [h1, ← Real.mul_rpow (Real.rpow_nonneg hbase_pos.le _) (by unfold tailH; norm_num)]
      congr 1
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      field_simp [hp.ne', h1pR_pos.ne']; ring
    have hu_ineq := rpow_neg_two_thirds_ge huj_bd.1 huj_bd.2
    have htj_q : tailQ ^ j * tj = tailH * (tailQ ^ 4) ^ j := by
      dsimp [tj, tailR]; rw [← mul_assoc, mul_comm (tailQ ^ j) tailH, mul_assoc,
        ← pow_mul, ← pow_add, show j + 3 * j = 4 * j by omega, pow_mul]
    have htj_q2 : tailQ ^ j * tj ^ 2 = tailH ^ 2 * (tailQ ^ 7) ^ j := by
      dsimp [tj, tailR]; rw [mul_pow, ← mul_assoc, mul_comm (tailQ ^ j) (tailH ^ 2), mul_assoc,
        ← pow_mul, ← pow_mul, ← pow_add, show j + 3 * (j * 2) = 7 * j by omega, pow_mul]
    have hrew_l : (1 - tailR) * (tailQ ^ j + (2 / 3) * tailA1 * tailH * (tailQ ^ 4) ^ j -
        (2 / 3) * tailA2 * tailH ^ 2 * (tailQ ^ 7) ^ j) * ((T_P : ℝ) / certS) =
        (1 - tailR) * tailQ ^ j * (1 + (2 / 3 : ℝ) * uj) * ((T_P : ℝ) / certS) := by
      have hq1 : (2 / 3) * tailA1 * tailH * (tailQ ^ 4) ^ j = (2 / 3) * tailA1 * (tailQ ^ j * tj) := by
        rw [htj_q]; ring
      have hq2 : (2 / 3) * tailA2 * tailH ^ 2 * (tailQ ^ 7) ^ j = (2 / 3) * tailA2 * (tailQ ^ j * tj ^ 2) := by
        rw [htj_q2]; ring
      rw [hq1, hq2]; dsimp [uj]; ring
    have hrew_r : (1 - tailR) * tj *
        ((p * ((3 / 2) * (1 + tailR))) ^ (-(2 / 3 : ℝ)) * tj ^ (-(2 / 3 : ℝ)) *
          (1 - uj) ^ (-(2 / 3 : ℝ))) =
        (1 - tailR) * tailQ ^ j * (1 - uj) ^ (-(2 / 3 : ℝ)) *
          ((4 * tailH / (9 * (1 + tailR) ^ 2 * p ^ 2)) ^ (1 / 3 : ℝ)) := by
      calc _ = (1 - tailR) * (tj * tj ^ (-(2 / 3 : ℝ))) *
              (p * ((3 / 2) * (1 + tailR))) ^ (-(2 / 3 : ℝ)) * (1 - uj) ^ (-(2 / 3 : ℝ)) := by ring
        _ = (1 - tailR) * tailQ ^ j * (1 - uj) ^ (-(2 / 3 : ℝ)) *
              ((p * ((3 / 2) * (1 + tailR))) ^ (-(2 / 3 : ℝ)) * tailH ^ (1 / 3 : ℝ)) := by
              rw [htj_13]; ring
        _ = _ := by rw [hcoeff_eq]
    rw [hrew_l, hrew_r]
    have hq_nn : 0 ≤ (1 - tailR) * tailQ ^ j := mul_nonneg h1mR_pos.le (by unfold tailQ; positivity)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hu_ineq hq_nn)
      hTP_le hTP_nn
      (mul_nonneg hq_nn (Real.rpow_nonneg (by linarith) _))
  have hgeom_eq : ∑ j ∈ range tailM, (1 - tailR) *
      (tailQ ^ j + (2 / 3) * tailA1 * tailH * (tailQ ^ 4) ^ j -
        (2 / 3) * tailA2 * tailH ^ 2 * (tailQ ^ 7) ^ j) = tailGeomFin := by
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      geom_sum_eq (by unfold tailQ; norm_num : tailQ ≠ 1),
      geom_sum_eq (by unfold tailQ; norm_num : tailQ ^ 4 ≠ 1),
      geom_sum_eq (by unfold tailQ; norm_num : tailQ ^ 7 ≠ 1)]
    rw [← pow_mul, ← pow_mul]
    unfold tailGeomFin
    have h1 : (tailQ ^ tailM - 1) / (tailQ - 1) = (1 - tailQ ^ tailM) / (1 - tailQ) := by
      rw [← neg_div_neg_eq]; ring_nf
    have h4 : (tailQ ^ (4 * tailM) - 1) / (tailQ ^ 4 - 1) = (1 - tailQ ^ (4 * tailM)) / (1 - tailQ ^ 4) := by
      rw [← neg_div_neg_eq]; ring_nf
    have h7 : (tailQ ^ (7 * tailM) - 1) / (tailQ ^ 7 - 1) = (1 - tailQ ^ (7 * tailM)) / (1 - tailQ ^ 7) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1, h4, h7]; ring
  calc tailGeomFin * ((T_P : ℝ) / certS)
      = ∑ j ∈ range tailM, (1 - tailR) *
          (tailQ ^ j + (2 / 3) * tailA1 * tailH * (tailQ ^ 4) ^ j -
            (2 / 3) * tailA2 * tailH ^ 2 * (tailQ ^ 7) ^ j) * ((T_P : ℝ) / certS) := by
        rw [← hgeom_eq, sum_mul]
    _ ≤ _ := sum_le_sum fun j _ ↦ hstep_j j

private theorem tail_err_sum_le (p aR : ℝ) (hpa_le1 : p * (2 * aR - p) ≤ 1) :
    (∑ j ∈ range tailM,
      let tj := tailH * tailR ^ j
      let yj := 1 - tj
      let yj1 := 1 - tailR * tj
      let dyj := yj1 - yj
      let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
      dyj * (1 / yj ^ 2 + (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8))) ≤
    (certErrRat : ℝ) / 100000 := by
  have hr_val : 97 / 100 ≤ tailR ∧ tailR ≤ 98 / 100 := by unfold tailR tailQ; norm_num
  have h1mR_pos : 0 < 1 - tailR := by linarith
  have h1pR_pos : 0 < 1 + tailR := by linarith
  have hA1 : 98 / 100 ≤ tailA1 ∧ tailA1 ≤ 99 / 100 := by unfold tailA1 tailR tailQ; norm_num
  have hA2 : 32 / 100 ≤ tailA2 ∧ tailA2 ≤ 34 / 100 := by unfold tailA2 tailR tailQ; norm_num
  have hY0_pos : 0 < tailY0 := by unfold tailY0; norm_num
  have hstep_e (j : ℕ) :
      let tj := tailH * tailR ^ j
      let yj := 1 - tj
      let yj1 := 1 - tailR * tj
      let dyj := yj1 - yj
      let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
      dyj * (1 / yj ^ 2 + (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8)) ≤
      (1 / yj - 1 / yj1) +
        (1 - tailR) ^ 2 * tailH ^ 2 / tailY0 ^ 3 * (tailQ ^ 6) ^ j +
        9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8) * (tailQ ^ 9) ^ j := by
    dsimp only
    let tj : ℝ := tailH * tailR ^ j
    let yj : ℝ := 1 - tj
    let yj1 : ℝ := 1 - tailR * tj
    let dyj : ℝ := yj1 - yj
    let Cj : ℝ := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
    have htj_pos : 0 < tj := by dsimp [tj, tailH, tailR, tailQ]; positivity
    have htj_le : tj ≤ tailH := mul_le_of_le_one_right (by unfold tailH; norm_num)
      (pow_le_one₀ (by unfold tailR tailQ; positivity) (by unfold tailR tailQ; norm_num))
    have htj_h : tj ≤ 2 / 25 := by dsimp [tailH] at htj_le; exact htj_le
    have hyj_ge : tailY0 ≤ yj := by dsimp [yj]; unfold tailY0; have : tailH = 2 / 25 := rfl; linarith
    have hyj_pos : 0 < yj := lt_of_lt_of_le hY0_pos hyj_ge
    have hdyj_eq : dyj = (1 - tailR) * tj := by dsimp [dyj, yj1, yj]; ring
    have hdyj_pos : 0 < dyj := by rw [hdyj_eq]; exact mul_pos h1mR_pos htj_pos
    have hyj1_ge : tailY0 ≤ yj1 := by linarith
    have hyj1_pos : 0 < yj1 := lt_of_lt_of_le hY0_pos hyj1_ge
    have he1 : dyj / yj ^ 2 ≤ (1 / yj - 1 / yj1) + dyj ^ 2 / tailY0 ^ 3 := by
      have hdiff : dyj / yj ^ 2 - (1 / yj - 1 / yj1) = dyj ^ 2 / (yj ^ 2 * yj1) := by
        dsimp [dyj]; field_simp [hyj_pos.ne', hyj1_pos.ne']
      have hden : tailY0 ^ 3 ≤ yj ^ 2 * yj1 := by
        have h1 := pow_le_pow_left₀ hY0_pos.le hyj_ge 2
        calc tailY0 ^ 3 = tailY0 ^ 2 * tailY0 := by ring
          _ ≤ yj ^ 2 * yj1 := mul_le_mul h1 hyj1_ge hY0_pos.le (sq_nonneg yj)
      have hle := div_le_div_of_nonneg_left (sq_nonneg dyj) (pow_pos hY0_pos 3) hden
      linarith
    have hdyj2 : dyj ^ 2 = (1 - tailR) ^ 2 * tailH ^ 2 * (tailQ ^ 6) ^ j := by
      rw [hdyj_eq]; dsimp [tj, tailR]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 3 * (j * 2) = 6 * j by omega, pow_mul]; ring
    have h1mCj_ub : 0 ≤ 1 - Cj ∧ 1 - Cj ≤ 3 * tj := by
      have h1mCj_eq : 1 - Cj =
          (3 / 2) * (1 + tailR) * tj * (1 - tailA1 * tj + tailA2 * tj ^ 2) := by
        dsimp [Cj]; rw [hdyj_eq]; dsimp [yj1, yj, tailA1, tailA2]
        field_simp [h1mR_pos.ne', h1pR_pos.ne', htj_pos.ne']
        ring
      have hpoly_lo : 0 ≤ 1 - tailA1 * tj + tailA2 * tj ^ 2 := by
        have h1 : tailA1 * tj ≤ 1 := by nlinarith [hA1.2, htj_h]
        have h2 : 0 ≤ tailA2 * tj ^ 2 := by nlinarith [hA2.1, sq_nonneg tj]
        linarith
      have hpoly_hi : 1 - tailA1 * tj + tailA2 * tj ^ 2 ≤ 1 := by
        have h0 : tailA2 * tj ≤ tailA1 := by nlinarith [hA1.1, hA2.2, htj_h]
        have hsub : 0 ≤ (tailA1 - tailA2 * tj) * tj := mul_nonneg (by linarith) htj_pos.le
        linarith
      rw [h1mCj_eq]; constructor
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1pR_pos.le) htj_pos.le) hpoly_lo
      · calc (3 / 2) * (1 + tailR) * tj * (1 - tailA1 * tj + tailA2 * tj ^ 2)
            ≤ (3 / 2) * (1 + tailR) * tj * 1 :=
              mul_le_mul_of_nonneg_left hpoly_hi (by linarith [mul_pos h1pR_pos htj_pos])
          _ ≤ 3 * tj := by nlinarith [hr_val.2, htj_pos]
    have he2 : dyj * ((p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8)) ≤
        9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8) * (tailQ ^ 9) ^ j := by
      have hsq : (1 - Cj) ^ 2 ≤ 9 * tj ^ 2 := by
        calc (1 - Cj) ^ 2 ≤ (3 * tj) ^ 2 := pow_le_pow_left₀ h1mCj_ub.1 h1mCj_ub.2 2
          _ = 9 * tj ^ 2 := by ring
      have hy8 : tailY0 ^ 8 ≤ yj ^ 8 := pow_le_pow_left₀ hY0_pos.le hyj_ge 8
      have hnum : p * (2 * aR - p) * (1 - Cj) ^ 2 ≤ 9 * tj ^ 2 :=
        (mul_le_mul_of_nonneg_right hpa_le1 (sq_nonneg _)).trans (by linarith)
      have ht3 : dyj * (9 * tj ^ 2) = 9 * (1 - tailR) * tailH ^ 3 * (tailQ ^ 9) ^ j := by
        rw [hdyj_eq]; dsimp [tj, tailR]
        have hpow : (tailQ ^ 3) ^ j * ((tailQ ^ 3) ^ j) ^ 2 = (tailQ ^ 9) ^ j := by
          rw [← pow_mul, ← pow_mul, ← pow_add, show 3 * j + 3 * j * 2 = 9 * j by omega, pow_mul]
        calc (1 - tailQ ^ 3) * (tailH * (tailQ ^ 3) ^ j) * (9 * (tailH * (tailQ ^ 3) ^ j) ^ 2)
            = 9 * (1 - tailQ ^ 3) * tailH ^ 3 * ((tailQ ^ 3) ^ j * ((tailQ ^ 3) ^ j) ^ 2) := by ring
          _ = _ := by rw [hpow]
      calc dyj * ((p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8))
          ≤ dyj * ((9 * tj ^ 2) / (4 * tailY0 ^ 8)) :=
            mul_le_mul_of_nonneg_left
              ((div_le_div_of_nonneg_right hnum (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
              hdyj_pos.le
        _ = dyj * (9 * tj ^ 2) / (4 * tailY0 ^ 8) := by ring
        _ = _ := by rw [ht3]; ring
    have hrew_he1 : (1 - tailR) ^ 2 * tailH ^ 2 * (tailQ ^ 6) ^ j / tailY0 ^ 3 =
        (1 - tailR) ^ 2 * tailH ^ 2 / tailY0 ^ 3 * (tailQ ^ 6) ^ j := by ring
    rw [mul_add, mul_one_div]
    rw [hdyj2, hrew_he1] at he1
    linarith [he1, he2]
  have htele : ∑ j ∈ range tailM, (1 / (1 - tailH * tailR ^ j) - 1 / (1 - tailR * (tailH * tailR ^ j))) ≤
      1 / tailY0 - 1 := by
    have hgen (M : ℕ) : ∑ j ∈ range M,
        (1 / (1 - tailH * tailR ^ j) - 1 / (1 - tailH * tailR ^ (j + 1))) =
        1 / (1 - tailH) - 1 / (1 - tailH * tailR ^ M) := by
      induction M with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; ring
    have hrew : ∑ j ∈ range tailM,
        (1 / (1 - tailH * tailR ^ j) - 1 / (1 - tailR * (tailH * tailR ^ j))) =
        1 / (1 - tailH) - 1 / (1 - tailH * tailR ^ tailM) := by
      rw [← hgen tailM]
      exact sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hrew]
    have h0 : 1 - tailH = tailY0 := by unfold tailH tailY0; norm_num
    have h1 : 1 - tailH * tailR ^ tailM ≤ 1 := by
      have : 0 ≤ tailH * tailR ^ tailM := by unfold tailH tailR tailQ; positivity
      linarith
    have hpos : 0 < 1 - tailH * tailR ^ tailM := by
      have : tailH * tailR ^ tailM ≤ tailH := mul_le_of_le_one_right (by unfold tailH; norm_num)
        (pow_le_one₀ (by unfold tailR tailQ; positivity) (by unfold tailR tailQ; norm_num))
      have hh : tailH = 2 / 25 := rfl; linarith
    rw [h0]
    have : 1 ≤ 1 / (1 - tailH * tailR ^ tailM) := one_le_one_div hpos h1
    linarith
  have hg6 : ∑ j ∈ range tailM, (tailQ ^ 6) ^ j ≤ 1 / (1 - tailQ ^ 6) := by
    rw [geom_sum_eq (by unfold tailQ; norm_num : tailQ ^ 6 ≠ 1)]
    have hsw : ((tailQ ^ 6) ^ tailM - 1) / (tailQ ^ 6 - 1) =
        (1 - (tailQ ^ 6) ^ tailM) / (1 - tailQ ^ 6) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hsw]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (tailQ ^ 6) ^ tailM by unfold tailQ; positivity])
      (by unfold tailQ; norm_num)
  have hg9 : ∑ j ∈ range tailM, (tailQ ^ 9) ^ j ≤ 1 / (1 - tailQ ^ 9) := by
    rw [geom_sum_eq (by unfold tailQ; norm_num : tailQ ^ 9 ≠ 1)]
    have hsw : ((tailQ ^ 9) ^ tailM - 1) / (tailQ ^ 9 - 1) =
        (1 - (tailQ ^ 9) ^ tailM) / (1 - tailQ ^ 9) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hsw]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (tailQ ^ 9) ^ tailM by unfold tailQ; positivity])
      (by unfold tailQ; norm_num)
  calc _ ≤ ∑ j ∈ range tailM,
        ((1 / (1 - tailH * tailR ^ j) - 1 / (1 - tailR * (tailH * tailR ^ j))) +
          (1 - tailR) ^ 2 * tailH ^ 2 / tailY0 ^ 3 * (tailQ ^ 6) ^ j +
          9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8) * (tailQ ^ 9) ^ j) :=
        sum_le_sum fun j _ ↦ hstep_e j
    _ = _ + _ + _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (1 / tailY0 - 1) +
        (1 - tailR) ^ 2 * tailH ^ 2 / tailY0 ^ 3 * (1 / (1 - tailQ ^ 6)) +
        9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8) * (1 / (1 - tailQ ^ 9)) :=
        add_le_add (add_le_add htele
          (mul_le_mul_of_nonneg_left hg6 (by unfold tailR tailQ tailH tailY0; positivity)))
          (mul_le_mul_of_nonneg_left hg9 (by unfold tailR tailQ tailH tailY0; positivity))
    _ ≤ (certErrRat : ℝ) / 100000 := by
        have he1 : (1 - tailR) ^ 2 * tailH ^ 2 / tailY0 ^ 3 * (1 / (1 - tailQ ^ 6)) =
            (1 - tailR) ^ 2 * tailH ^ 2 / (tailY0 ^ 3 * (1 - tailQ ^ 6)) := by
          rw [mul_one_div, div_div]
        have he2 : 9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8) * (1 / (1 - tailQ ^ 9)) =
            9 * (1 - tailR) * tailH ^ 3 / (4 * tailY0 ^ 8 * (1 - tailQ ^ 9)) := by
          rw [mul_one_div, div_div]
        rw [he1, he2]
        exact tail_err_le

private structure RankCtx where
  m' : ℝ
  hm'_pos : 0 < m'
  a : ℕ → ℕ
  ha_strict : StrictMono a
  ha_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < a k
  ha_diff_cube : ∀ {v w : ℕ}, 1 ≤ v → v < w → (w - v) ^ 3 ≤ 81 * (a w - a v)
  ha_signed_inj :
    Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ (Nat.cast (a t.1) : ℤ) + (Nat.cast (a t.2.1) : ℤ) - (Nat.cast (a t.2.2) : ℤ))
      {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
        t.1 < t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  ha_signed_ne_zero : ∀ {i j k : ℕ}, 1 ≤ i → 1 ≤ j → 1 ≤ k →
    (Nat.cast (a i) : ℤ) + (Nat.cast (a j) : ℤ) - (Nat.cast (a k) : ℤ) ≠ 0
  K₁ : ℕ
  W₀ : ℕ
  hK₁_ge2 : 2 ≤ K₁
  hW₀_ge_2K₁ : 2 * K₁ ≤ W₀
  hW₀_ge1 : 1 ≤ W₀
  hb_le_cube : ∀ {k : ℕ}, K₁ ≤ k → m' ^ 3 * (Nat.cast (a k) : ℝ) ≤ (k : ℝ) ^ 3

private lemma pow4_sub_le_four_mul_cube (n : ℕ) : (n + 1) ^ 4 - n ^ 4 ≤ 4 * (n + 1) ^ 3 := by
  zify [Nat.pow_le_pow_left (Nat.le_succ n) 4]
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℤ)]

private lemma four_mul_cube_le_pow4_sub (n : ℕ) : 4 * n ^ 3 ≤ (n + 1) ^ 4 - n ^ 4 := by
  zify [Nat.pow_le_pow_left (Nat.le_succ n) 4]
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℤ)]

private lemma combine_t1 {M1 Cr K1 sq T main a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (hM1 : 0 < M1) (hK1 : 0 ≤ K1)
    (htot : 2 / M1 * a₁ - 1 / M1 ^ 2 * a₂ + 1 / M1 ^ 2 * a₄ - 1 / M1 ^ 2 * a₃ -
      2 * K1 / M1 * sq ≤ T)
    (hmain : main = 2 / M1 * b₁ - 1 / M1 ^ 2 * b₂ + 1 / M1 ^ 2 * b₄ - 1 / M1 ^ 2 * b₃)
    (h1 : -Cr ≤ a₁ - b₁) (h2 : a₂ - b₂ ≤ Cr) (h3 : a₃ - b₃ ≤ Cr) (h4 : -Cr ≤ a₄ - b₄)
    (hsq : sq ≤ 2) :
    main - ((2 / M1 + 3 / M1 ^ 2) * Cr + 4 * K1 / M1) ≤ T := by
  have hM1p : 0 ≤ 2 / M1 := by positivity
  have hM2p : 0 ≤ 1 / M1 ^ 2 := by positivity
  have hKp : 0 ≤ 2 * K1 / M1 := by positivity
  calc main - ((2 / M1 + 3 / M1 ^ 2) * Cr + 4 * K1 / M1)
      = (2 / M1) * (b₁ - Cr) - (1 / M1 ^ 2) * (b₂ + Cr) + (1 / M1 ^ 2) * (b₄ - Cr) -
        (1 / M1 ^ 2) * (b₃ + Cr) - (2 * K1 / M1) * 2 := by rw [hmain]; ring
    _ ≤ (2 / M1) * a₁ - (1 / M1 ^ 2) * a₂ + (1 / M1 ^ 2) * a₄ - (1 / M1 ^ 2) * a₃ -
        (2 * K1 / M1) * sq := by
        have e1 := mul_le_mul_of_nonneg_left (show b₁ - Cr ≤ a₁ by linarith) hM1p
        have e2 := mul_le_mul_of_nonneg_left (show a₂ ≤ b₂ + Cr by linarith) hM2p
        have e3 := mul_le_mul_of_nonneg_left (show a₃ ≤ b₃ + Cr by linarith) hM2p
        have e4 := mul_le_mul_of_nonneg_left (show b₄ - Cr ≤ a₄ by linarith) hM2p
        have es := mul_le_mul_of_nonneg_left hsq hKp
        linarith
    _ ≤ T := htot

private lemma t2_high_inner_rw (sx sy : Finset ℕ) (invW3 gw q alpha : ℝ)
    (g fu fv : ℕ → ℝ) :
    invW3 * (∑ v ∈ sy, ∑ u ∈ sx,
        (2 * q - q ^ 2 * (g u + g v - gw) - alpha * (fu u + fv v - g u - g v))) =
      2 * q * (invW3 * (sx.card : ℝ) * (sy.card : ℝ)) +
      q ^ 2 * (invW3 * (sx.card : ℝ) * (sy.card : ℝ) * gw) -
      q ^ 2 * (invW3 * (sy.card : ℝ) * ∑ u ∈ sx, g u) -
      q ^ 2 * (invW3 * (sx.card : ℝ) * ∑ v ∈ sy, g v) -
      alpha * (invW3 * (sy.card : ℝ) * ∑ u ∈ sx, fu u) -
      alpha * (invW3 * (sx.card : ℝ) * ∑ v ∈ sy, fv v) +
      alpha * (invW3 * (sy.card : ℝ) * ∑ u ∈ sx, g u) +
      alpha * (invW3 * (sx.card : ℝ) * ∑ v ∈ sy, g v) := by
  have hin (v : ℕ) : ∑ u ∈ sx,
      (2 * q - q ^ 2 * (g u + g v - gw) - alpha * (fu u + fv v - g u - g v)) =
      (sx.card : ℝ) * (2 * q + q ^ 2 * gw - q ^ 2 * g v - alpha * fv v + alpha * g v) -
      q ^ 2 * (∑ u ∈ sx, g u) - alpha * (∑ u ∈ sx, fu u) + alpha * (∑ u ∈ sx, g u) := by
    have hpt : ∑ u ∈ sx,
        (2 * q - q ^ 2 * (g u + g v - gw) - alpha * (fu u + fv v - g u - g v)) =
        ∑ u ∈ sx, ((2 * q + q ^ 2 * gw - q ^ 2 * g v - alpha * fv v + alpha * g v) -
          q ^ 2 * g u - alpha * fu u + alpha * g u) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, ← mul_sum]
  simp_rw [hin]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hsv : ∑ v ∈ sy,
      (sx.card : ℝ) * (2 * q + q ^ 2 * gw - q ^ 2 * g v - alpha * fv v + alpha * g v) =
      (sy.card : ℝ) * (sx.card : ℝ) * (2 * q + q ^ 2 * gw) -
      (sx.card : ℝ) * q ^ 2 * (∑ v ∈ sy, g v) -
      (sx.card : ℝ) * alpha * (∑ v ∈ sy, fv v) +
      (sx.card : ℝ) * alpha * (∑ v ∈ sy, g v) := by
    have hpt : ∑ v ∈ sy,
        (sx.card : ℝ) * (2 * q + q ^ 2 * gw - q ^ 2 * g v - alpha * fv v + alpha * g v) =
        ∑ v ∈ sy, ((sx.card : ℝ) * (2 * q + q ^ 2 * gw) -
          (sx.card : ℝ) * q ^ 2 * g v - (sx.card : ℝ) * alpha * fv v +
          (sx.card : ℝ) * alpha * g v) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, ← mul_sum]; ring
  rw [hsv]; ring

private lemma tail_strip_combine {beta alpha Cw K1 dmin sq T main a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (halpha : 0 ≤ alpha) (hK1 : 0 ≤ K1) (hdmin : 0 < dmin)
    (htot : beta * a₁ - alpha * a₂ + alpha * a₃ - 5 / 4 * (K1 / dmin) * sq ≤ T)
    (hmain : main = beta * b₁ - alpha * b₂ + alpha * b₃)
    (h1 : |a₁ - b₁| ≤ 4) (h2 : |a₂ - b₂| ≤ 4) (h3 : |a₃ - b₃| ≤ Cw) (hsq : sq ≤ 2) :
    main - ((|beta| + alpha) * 4 + alpha * Cw + 5 / 4 * (K1 / dmin) * 2) ≤ T := by
  have e1 : |beta * (a₁ - b₁)| ≤ |beta| * 4 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg beta)
  have e1' : -(|beta| * 4) ≤ beta * a₁ - beta * b₁ := by
    have := (abs_le.mp e1).1; rwa [mul_sub] at this
  have e2 : alpha * a₂ - alpha * b₂ ≤ alpha * 4 := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp h2).2 halpha; rwa [mul_sub] at this
  have e3 : -(alpha * Cw) ≤ alpha * a₃ - alpha * b₃ := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 halpha
    rw [mul_sub] at this; linarith
  have es : 5 / 4 * (K1 / dmin) * sq ≤ 5 / 4 * (K1 / dmin) * 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hC : (|beta| + alpha) * 4 = |beta| * 4 + alpha * 4 := by ring
  linarith

private lemma tail_tan_eq (Kstar yj d0 d alpha beta : ℝ) (hd0 : 0 < d0)
    (hα : alpha = (2 / 3) * Kstar * d0 ^ (-(5 / 3 : ℝ)) + d0 / (2 * yj ^ 8))
    (hβ : beta = (5 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) - 1 / yj ^ 2 + d0 ^ 2 / (4 * yj ^ 8)) :
    Kstar * d0 ^ (-(2 / 3 : ℝ)) - yj ^ (-2 : ℤ) - d0 ^ 2 / (4 * yj ^ 8) + (-alpha) * (d - d0) =
      beta - alpha * d := by
  have hd0_pow : d0 ^ (-(5 / 3 : ℝ)) * d0 = d0 ^ (-(2 / 3 : ℝ)) := by
    conv_rhs => rw [show (-(2 / 3 : ℝ)) = -(5 / 3 : ℝ) + 1 by norm_num]
    rw [Real.rpow_add hd0, Real.rpow_one]
  have hyz : yj ^ (-2 : ℤ) = 1 / yj ^ 2 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, one_div]
  have hαd : alpha * d0 = (2 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) + d0 ^ 2 / (2 * yj ^ 8) := by
    rw [hα]
    have : d0 / (2 * yj ^ 8) * d0 = d0 ^ 2 / (2 * yj ^ 8) := by ring
    linear_combination (2 / 3 : ℝ) * Kstar * hd0_pow + this
  rw [hyz, hβ]
  linear_combination hαd

private lemma tail_main_eq (Kstar p aR yj Cj H G dyj d0 alpha beta : ℝ)
    (hp : 0 < p) (hyj : 0 < yj) (hH : 0 < H) (haR : aR = G / H)
    (hd0 : d0 = p * (1 - Cj)) (hd0_pos : 0 < d0)
    (hα : alpha = (2 / 3) * Kstar * d0 ^ (-(5 / 3 : ℝ)) + d0 / (2 * yj ^ 8))
    (hβ : beta = (5 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) - 1 / yj ^ 2 + d0 ^ 2 / (4 * yj ^ 8)) :
    dyj * (Kstar * d0 ^ (-(2 / 3 : ℝ)) * (5 * p - 2 * aR) / (3 * p) -
      1 / yj ^ 2 - (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8)) * H =
    beta * (dyj * H) - alpha * (dyj * G) + alpha * (dyj * Cj * G) := by
  symm
  rw [show beta * (dyj * H) - alpha * (dyj * G) + alpha * (dyj * Cj * G) =
      dyj * (beta * H - alpha * (1 - Cj) * G) by ring]
  have hd0_pow : d0 ^ (-(5 / 3 : ℝ)) * d0 = d0 ^ (-(2 / 3 : ℝ)) := by
    conv_rhs => rw [show (-(2 / 3 : ℝ)) = -(5 / 3 : ℝ) + 1 by norm_num]
    rw [Real.rpow_add hd0_pos, Real.rpow_one]
  have hG : G = aR * H := by rw [haR]; field_simp [hH.ne']
  have hterm : (2 / 3) * Kstar * d0 ^ (-(5 / 3 : ℝ)) * (1 - Cj) =
      (2 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) / p := by
    have h2 : d0 ^ (-(5 / 3 : ℝ)) * (1 - Cj) = d0 ^ (-(2 / 3 : ℝ)) / p := by
      rw [eq_div_iff hp.ne']
      calc d0 ^ (-(5 / 3 : ℝ)) * (1 - Cj) * p = d0 ^ (-(5 / 3 : ℝ)) * (p * (1 - Cj)) := by ring
        _ = d0 ^ (-(5 / 3 : ℝ)) * d0 := by rw [← hd0]
        _ = d0 ^ (-(2 / 3 : ℝ)) := hd0_pow
    linear_combination (2 / 3) * Kstar * h2
  have halpha_eq : alpha * (1 - Cj) =
      (2 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) / p + p * (1 - Cj) ^ 2 / (2 * yj ^ 8) := by
    rw [hα]
    have h2 : d0 / (2 * yj ^ 8) * (1 - Cj) = p * (1 - Cj) ^ 2 / (2 * yj ^ 8) := by
      rw [hd0]; ring
    linear_combination hterm + h2
  rw [halpha_eq, hβ, hd0, hG]
  field_simp [hp.ne', hyj.ne']; ring

private lemma combine_rect3 {M Cr drop1 drop2 dropUB C3 T main sumF a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (hM : 0 < M)
    (htot : sumF - drop1 - drop2 ≤ T)
    (hsum : sumF = 2 / M * a₁ - 1 / M ^ 2 * a₂ - 1 / M ^ 2 * a₄ + 1 / M ^ 2 * a₃)
    (hmain : main = 2 / M * b₁ - 1 / M ^ 2 * b₂ - 1 / M ^ 2 * b₄ + 1 / M ^ 2 * b₃)
    (hdrop : drop1 + drop2 ≤ dropUB)
    (hC : 2 / M * Cr + 1 / M ^ 2 * Cr + 1 / M ^ 2 * Cr + 1 / M ^ 2 * Cr + dropUB ≤ C3)
    (h1 : -Cr ≤ a₁ - b₁) (h2 : a₂ - b₂ ≤ Cr) (h3 : -Cr ≤ a₃ - b₃) (h4 : a₄ - b₄ ≤ Cr) :
    main - C3 ≤ T := by
  have h2M : 0 ≤ 2 / M := by positivity
  have hM2 : 0 ≤ 1 / M ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left (show b₁ - Cr ≤ a₁ by linarith) h2M
  have e2 := mul_le_mul_of_nonneg_left (show a₂ ≤ b₂ + Cr by linarith) hM2
  have e3 := mul_le_mul_of_nonneg_left (show b₃ - Cr ≤ a₃ by linarith) hM2
  have e4 := mul_le_mul_of_nonneg_left (show a₄ ≤ b₄ + Cr by linarith) hM2
  have hlin : (2 / M) * (b₁ - Cr) - (1 / M ^ 2) * (b₂ + Cr) - (1 / M ^ 2) * (b₄ + Cr) +
        (1 / M ^ 2) * (b₃ - Cr) =
      main - (2 / M * Cr + 1 / M ^ 2 * Cr + 1 / M ^ 2 * Cr + 1 / M ^ 2 * Cr) := by
    rw [hmain]; ring
  linarith

private lemma combine_t2_low {q cLoss Cr K1 sq T main a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (hq : 0 < q) (_hcLoss : 0 ≤ cLoss) (hCr : 0 ≤ Cr) (hK1 : 0 ≤ K1)
    (htot : (q - cLoss) * a₁ - (q ^ 2 - cLoss) * a₂ + q ^ 2 * a₃ + q ^ 2 * a₄ -
      (q + 2 * q ^ 2) * K1 * sq ≤ T)
    (hleaf : main = (q - cLoss) * b₁ - (q ^ 2 - cLoss) * b₂ + q ^ 2 * b₃ + q ^ 2 * b₄)
    (hA : |(q - cLoss) * (a₁ - b₁)| ≤ (q + cLoss) * Cr)
    (hB : |(q ^ 2 - cLoss) * (a₂ - b₂)| ≤ (q ^ 2 + cLoss) * Cr)
    (hC : -Cr ≤ a₃ - b₃) (hD : -Cr ≤ a₄ - b₄) (hsq : sq ≤ 2) :
    main - ((q + 4 * q ^ 2 + 2 * cLoss) * Cr + 2 * (q + 2 * q ^ 2) * K1) ≤ T := by
  have hA' : -((q + cLoss) * Cr) ≤ (q - cLoss) * a₁ - (q - cLoss) * b₁ := by
    have := (abs_le.mp hA).1; rwa [mul_sub] at this
  have hB' : (q ^ 2 - cLoss) * a₂ - (q ^ 2 - cLoss) * b₂ ≤ (q ^ 2 + cLoss) * Cr := by
    have := (abs_le.mp hB).2; rwa [mul_sub] at this
  have hC' : -(q ^ 2 * Cr) ≤ q ^ 2 * a₃ - q ^ 2 * b₃ := by
    have := mul_le_mul_of_nonneg_left hC (sq_nonneg q); rwa [mul_sub, mul_neg] at this
  have hD' : -(q ^ 2 * Cr) ≤ q ^ 2 * a₄ - q ^ 2 * b₄ := by
    have := mul_le_mul_of_nonneg_left hD (sq_nonneg q); rwa [mul_sub, mul_neg] at this
  have hsq' : (q + 2 * q ^ 2) * K1 * sq ≤ 2 * (q + 2 * q ^ 2) * K1 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (q + 2 * q ^ 2) * K1)
    linarith
  have hCeq : (q + 4 * q ^ 2 + 2 * cLoss) * Cr =
      (q + cLoss) * Cr + (q ^ 2 + cLoss) * Cr + q ^ 2 * Cr + q ^ 2 * Cr + q ^ 2 * Cr := by ring
  have hq2Cr : 0 ≤ q ^ 2 * Cr := by positivity
  linarith

private lemma combine_t2_high {q alpha cLoss Cr Ci K1 sq T main dxdy UL_Mq dH dG
    a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ i₃ bi₃ i₄ bi₄ : ℝ}
    (hq : 0 < q) (halpha : 0 ≤ alpha) (hK1 : 0 ≤ K1)
    (htot : 2 * q * a₁ + q ^ 2 * a₂ - q ^ 2 * a₃ - q ^ 2 * a₄ -
      alpha * i₃ - alpha * i₄ + alpha * a₃ + alpha * a₄ - (2 * q + q ^ 2) * K1 * sq ≤ T)
    (hleaf : main = 2 * q * b₁ + q ^ 2 * b₂ - q ^ 2 * b₃ - q ^ 2 * b₄ - dxdy * cLoss * (dH - dG))
    (halpha_comb : alpha * bi₃ + alpha * bi₄ - alpha * b₃ - alpha * b₄ = dxdy * UL_Mq * (dH - dG))
    (hloss : dxdy * UL_Mq * (dH - dG) ≤ dxdy * cLoss * (dH - dG))
    (h1 : -Cr ≤ a₁ - b₁) (h2 : -Cr ≤ a₂ - b₂)
    (h3h : a₃ - b₃ ≤ Cr) (h4h : a₄ - b₄ ≤ Cr)
    (hi3 : i₃ - bi₃ ≤ Ci) (hi4 : i₄ - bi₄ ≤ Ci)
    (h3l : -Cr ≤ a₃ - b₃) (h4l : -Cr ≤ a₄ - b₄)
    (hsq : sq ≤ 2) :
    main - ((2 * q + 3 * q ^ 2) * Cr + alpha * (2 * Ci + 2 * Cr) + 2 * (2 * q + q ^ 2) * K1) ≤ T := by
  have e1 : -(2 * q * Cr) ≤ 2 * q * a₁ - 2 * q * b₁ := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * q); rwa [mul_sub, mul_neg] at this
  have e2 : -(q ^ 2 * Cr) ≤ q ^ 2 * a₂ - q ^ 2 * b₂ := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg q); rwa [mul_sub, mul_neg] at this
  have e3h : q ^ 2 * a₃ - q ^ 2 * b₃ ≤ q ^ 2 * Cr := by
    have := mul_le_mul_of_nonneg_left h3h (sq_nonneg q); rwa [mul_sub] at this
  have e4h : q ^ 2 * a₄ - q ^ 2 * b₄ ≤ q ^ 2 * Cr := by
    have := mul_le_mul_of_nonneg_left h4h (sq_nonneg q); rwa [mul_sub] at this
  have ei3 : alpha * i₃ - alpha * bi₃ ≤ alpha * Ci := by
    have := mul_le_mul_of_nonneg_left hi3 halpha; rwa [mul_sub] at this
  have ei4 : alpha * i₄ - alpha * bi₄ ≤ alpha * Ci := by
    have := mul_le_mul_of_nonneg_left hi4 halpha; rwa [mul_sub] at this
  have e3l : -(alpha * Cr) ≤ alpha * a₃ - alpha * b₃ := by
    have := mul_le_mul_of_nonneg_left h3l halpha; rwa [mul_sub, mul_neg] at this
  have e4l : -(alpha * Cr) ≤ alpha * a₄ - alpha * b₄ := by
    have := mul_le_mul_of_nonneg_left h4l halpha; rwa [mul_sub, mul_neg] at this
  have esq : (2 * q + q ^ 2) * K1 * sq ≤ 2 * (2 * q + q ^ 2) * K1 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (2 * q + q ^ 2) * K1)
    linarith
  have hCeq : (2 * q + 3 * q ^ 2) * Cr + alpha * (2 * Ci + 2 * Cr) =
      2 * q * Cr + q ^ 2 * Cr + q ^ 2 * Cr + q ^ 2 * Cr +
      alpha * Ci + alpha * Ci + alpha * Cr + alpha * Cr := by ring
  linarith

namespace RankCtx

private def b (c : RankCtx) (k : ℕ) : ℝ := c.m' ^ 3 * (Nat.cast (c.a k) : ℝ)
private def g (c : RankCtx) (k : ℕ) : ℝ := if c.K₁ ≤ k then c.b k else 0
private def Hsum (c : RankCtx) (R : ℕ) : ℝ := ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / w
private def Gsum (c : RankCtx) (R : ℕ) : ℝ := ∑ w ∈ Icc c.W₀ R, c.g w / (w : ℝ) ^ 4
private def T3 (c : RankCtx) (u v w : ℕ) : ℝ :=
  1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) +
  asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) +
  1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)
private def Total (c : RankCtx) (R : ℕ) : ℝ :=
  ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v, c.T3 u v w

private lemma hW₀_ge_K₁ (c : RankCtx) : c.K₁ ≤ c.W₀ := by have := c.hW₀_ge_2K₁; omega
private lemma hb_nonneg (c : RankCtx) (k : ℕ) : 0 ≤ c.b k := by
  dsimp [b]; exact mul_nonneg (pow_nonneg c.hm'_pos.le 3) (Nat.cast_nonneg _)
private lemma hb_pos (c : RankCtx) {k : ℕ} (hk : 1 ≤ k) : 0 < c.b k :=
  mul_pos (pow_pos c.hm'_pos 3) (Nat.cast_pos.mpr (c.ha_pos hk))
private lemma hg_bd (c : RankCtx) (k : ℕ) (_hk : 1 ≤ k) : 0 ≤ c.g k ∧ c.g k ≤ (k : ℝ) ^ 3 := by
  dsimp [g]; split_ifs with h
  · exact ⟨c.hb_nonneg k, c.hb_le_cube h⟩
  · exact ⟨le_rfl, by positivity⟩
private lemma hH_pos (c : RankCtx) {R : ℕ} (hR : c.W₀ ≤ R) : 0 < c.Hsum R :=
  sum_pos (fun w hw ↦ by
    have : 0 < w := by have := (mem_Icc.mp hw).1; have := c.hW₀_ge1; omega
    positivity) ⟨c.W₀, mem_Icc.mpr ⟨le_rfl, hR⟩⟩
private lemma hG_div_H_bd (c : RankCtx) {R : ℕ} (hR : c.W₀ ≤ R) :
    0 ≤ c.Gsum R / c.Hsum R ∧ c.Gsum R / c.Hsum R ≤ 1 := by
  have hHp := c.hH_pos hR
  constructor
  · exact div_nonneg (sum_nonneg fun w hw ↦ div_nonneg
      (c.hg_bd w (c.hW₀_ge1.trans (mem_Icc.mp hw).1)).1 (by positivity)) hHp.le
  · rw [div_le_one hHp]; dsimp [Gsum, Hsum]
    refine sum_le_sum fun w hw ↦ ?_
    have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    rw [show (1 : ℝ) / w = (w : ℝ) ^ 3 / (w : ℝ) ^ 4 by field_simp [hwp.ne']]
    exact div_le_div_of_nonneg_right (c.hg_bd w hw1).2 (by positivity)

private lemma hHG_nn (c : RankCtx) {R : ℕ} : 0 ≤ c.Hsum R - c.Gsum R := by
  dsimp [Hsum, Gsum]; rw [← sum_sub_distrib]
  refine sum_nonneg fun w hw ↦ ?_
  have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
  have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hgw : c.g w ≤ (w : ℝ) ^ 3 := (c.hg_bd w hw1).2
  have heq : (1 : ℝ) / w = (w : ℝ) ^ 3 / (w : ℝ) ^ 4 := by field_simp [hwp.ne']
  rw [heq, ← sub_div]
  exact div_nonneg (sub_nonneg.mpr hgw) (pow_nonneg hwp.le 4)

end RankCtx

private theorem rank_total_ub (c : RankCtx) : ∃ C_up : ℝ, 0 ≤ C_up ∧ ∀ R : ℕ, c.W₀ ≤ R →
    c.Total R ≤ (15 / (4 * c.m' ^ 3)) * c.Hsum R + C_up := by
  let C_up : ℝ := (1 / c.m' ^ 3) *
    (5 / 4 + Real.log 2 + 5 / 4 * (3 * Real.log (1 / c.m') + 3 * Real.log (c.W₀ : ℝ)))
  refine ⟨max C_up 0, le_max_right .., ?_⟩
  intro R hR
  let Triples : Finset (ℕ × ℕ × ℕ) :=
    (Icc 1 R ×ˢ (Icc 1 R ×ˢ Icc 1 R)).filter fun t ↦
      t.1 < t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let val (t : ℕ × ℕ × ℕ) : ℤ := (Nat.cast (c.a t.1) : ℤ) + (Nat.cast (c.a t.2.1) : ℤ) - (Nat.cast (c.a t.2.2) : ℤ)
  let term (t : ℕ × ℕ × ℕ) : ℝ := asymP (val t : ℝ)
  -- Map sorted (u, v, w) to 3 distinct triples in Triples
  have hT_le_Triples : c.Total R ≤ (1 / c.m' ^ 3) * ∑ t ∈ Triples, term t := by
    let SortT := (Icc c.W₀ R).sigma fun w ↦ (Ico 1 w).sigma fun v ↦ Ico 1 v
    have hLHS : c.Total R = (1 / c.m' ^ 3) * ∑ q ∈ SortT,
        (term (q.2.2, q.1, q.2.1) + term (q.2.2, q.2.1, q.1) + term (q.2.1, q.1, q.2.2)) := by
      dsimp [RankCtx.Total, SortT]
      rw [mul_sum]
      simp_rw [sum_sigma, mul_sum]
      refine sum_congr rfl fun w hw ↦ ?_
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by have := (mem_Icc.mp hw).1; have := c.hW₀_ge1; omega)
      refine sum_congr rfl fun v hv ↦ ?_
      refine sum_congr rfl fun u hu ↦ ?_
      have huv : u < v := (mem_Ico.mp hu).2
      have hvw : v < w := (mem_Ico.mp hv).2
      have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
      have hv1 : 1 ≤ v := (mem_Ico.mp hv).1
      have hw1 : 1 ≤ w := by omega
      have hav : c.a v < c.a w := c.ha_strict hvw
      have hau : c.a u < c.a w := c.ha_strict (huv.trans hvw)
      have hd1 : 0 < c.b w - c.b v + c.b u := by
        dsimp [RankCtx.b]; have : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast hav
        have : (0 : ℝ) < Nat.cast (c.a u) := Nat.cast_pos.mpr (c.ha_pos hu1)
        nlinarith [pow_pos c.hm'_pos 3]
      have hd3 : 0 < c.b w + c.b v - c.b u := by
        dsimp [RankCtx.b]; have : (Nat.cast (c.a u) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast hau
        have : (0 : ℝ) < Nat.cast (c.a v) := Nat.cast_pos.mpr (c.ha_pos hv1)
        nlinarith [pow_pos c.hm'_pos 3]
      have ht1 : (1 / (w : ℝ) ^ 3) * (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3)) =
          (1 / c.m' ^ 3) * term (u, w, v) := by
        dsimp [term, val, asymP]
        have hp_r : (0 : ℝ) < (Nat.cast (c.a u) : ℝ) + (Nat.cast (c.a w) : ℝ) - (Nat.cast (c.a v) : ℝ) := by
          have : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := Nat.cast_lt.mpr hav
          have : (0 : ℝ) < (Nat.cast (c.a u) : ℝ) := Nat.cast_pos.mpr (c.ha_pos hu1)
          linarith
        have hp_z : (0 : ℝ) < ((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a w) : ℤ) - (Nat.cast (c.a v) : ℤ) : ℤ) := by
          push_cast; exact hp_r
        rw [ite_eq_left hp_z]
        dsimp [RankCtx.b]; push_cast
        field_simp [hwp.ne', c.hm'_pos.ne',
          (show (Nat.cast (c.a w) : ℝ) - (Nat.cast (c.a v) : ℝ) + (Nat.cast (c.a u) : ℝ) ≠ 0 by linarith),
          hp_r.ne']
        ring
      have ht2 : (1 / (w : ℝ) ^ 3) * asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) =
          (1 / c.m' ^ 3) * term (u, v, w) := by
        rw [asymP_scale (pow_pos hwp 3)]
        dsimp [term, val]
        have hscale : (c.b u + c.b v - c.b w) = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) := by
          dsimp [RankCtx.b]; push_cast; ring
        rw [hscale, show c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) =
            (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) / (1 / c.m' ^ 3) by field_simp [c.hm'_pos.ne'],
          asymP_scale (div_pos one_pos (pow_pos c.hm'_pos 3))]
        field_simp [hwp.ne']
      have ht3 : (1 / (w : ℝ) ^ 3) * (1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) =
          (1 / c.m' ^ 3) * term (v, w, u) := by
        dsimp [term, val, asymP]
        have hp_r : (0 : ℝ) < (Nat.cast (c.a v) : ℝ) + (Nat.cast (c.a w) : ℝ) - (Nat.cast (c.a u) : ℝ) := by
          have : (Nat.cast (c.a u) : ℝ) < (Nat.cast (c.a w) : ℝ) := Nat.cast_lt.mpr hau
          have : (0 : ℝ) < (Nat.cast (c.a v) : ℝ) := Nat.cast_pos.mpr (c.ha_pos hv1)
          linarith
        have hp_z : (0 : ℝ) < ((Nat.cast (c.a v) : ℤ) + (Nat.cast (c.a w) : ℤ) - (Nat.cast (c.a u) : ℤ) : ℤ) := by
          push_cast; exact hp_r
        rw [ite_eq_left hp_z]
        dsimp [RankCtx.b]; push_cast
        field_simp [hwp.ne', c.hm'_pos.ne',
          (show (Nat.cast (c.a w) : ℝ) + (Nat.cast (c.a v) : ℝ) - (Nat.cast (c.a u) : ℝ) ≠ 0 by linarith),
          hp_r.ne']
        ring
      dsimp [RankCtx.T3]
      have hswap : term (u, w, v) + term (v, w, u) + term (u, v, w) =
          term (u, w, v) + term (v, w, u) + term (u, v, w) := rfl
      rw [mul_add, mul_add, ht1, ht2, ht3]; ring
    rw [hLHS]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (pow_nonneg c.hm'_pos.le 3))
    let fMap : (Σ _ : ℕ, Σ _ : ℕ, ℕ) × Fin 3 → ℕ × ℕ × ℕ := fun p ↦
      match p.2 with
      | ⟨0, _⟩ => (p.1.2.2, p.1.1, p.1.2.1)
      | ⟨1, _⟩ => (p.1.2.1, p.1.1, p.1.2.2)
      | ⟨2, _⟩ => (p.1.2.2, p.1.2.1, p.1.1)
    have hmaps : Set.MapsTo fMap (↑(SortT ×ˢ (univ : Finset (Fin 3))) : Set _) (↑Triples : Set _) := by
      rintro ⟨⟨w, v, u⟩, ⟨k, hk⟩⟩ hp
      obtain ⟨hq, _⟩ := mem_product.mp (mem_coe.mp hp)
      have hw := (mem_sigma.mp hq).1
      have hv := (mem_sigma.mp (mem_sigma.mp hq).2).1
      have hu := (mem_sigma.mp (mem_sigma.mp hq).2).2
      dsimp only at hw hv hu
      have hw' := mem_Icc.mp hw; have hv' := mem_Ico.mp hv; have hu' := mem_Ico.mp hu
      have hw1 : 1 ≤ w := c.hW₀_ge1.trans hw'.1
      rw [mem_coe]; simp only [Triples, mem_filter, mem_product, mem_Icc]
      match k, hk with
      | 0, _ => change ((1 ≤ u ∧ u ≤ R) ∧ (1 ≤ w ∧ w ≤ R) ∧ (1 ≤ v ∧ v ≤ R)) ∧ u < w ∧ u ≠ v ∧ w ≠ v
                exact ⟨⟨⟨hu'.1, by omega⟩, ⟨by omega, hw'.2⟩, ⟨hv'.1, by omega⟩⟩, by omega, by omega, by omega⟩
      | 1, _ => change ((1 ≤ v ∧ v ≤ R) ∧ (1 ≤ w ∧ w ≤ R) ∧ (1 ≤ u ∧ u ≤ R)) ∧ v < w ∧ v ≠ u ∧ w ≠ u
                exact ⟨⟨⟨hv'.1, by omega⟩, ⟨by omega, hw'.2⟩, ⟨hu'.1, by omega⟩⟩, by omega, by omega, by omega⟩
      | 2, _ => change ((1 ≤ u ∧ u ≤ R) ∧ (1 ≤ v ∧ v ≤ R) ∧ (1 ≤ w ∧ w ≤ R)) ∧ u < v ∧ u ≠ w ∧ v ≠ w
                exact ⟨⟨⟨hu'.1, by omega⟩, ⟨hv'.1, by omega⟩, ⟨by omega, hw'.2⟩⟩, by omega, by omega, by omega⟩
      | _ + 3, h => omega
    have hinj : Set.InjOn fMap (↑(SortT ×ˢ (univ : Finset (Fin 3))) : Set _) := by
      rintro ⟨⟨w₁, v₁, u₁⟩, i₁⟩ hp₁ ⟨⟨w₂, v₂, u₂⟩, i₂⟩ hp₂ he
      obtain ⟨hq₁, _⟩ := mem_product.mp (mem_coe.mp hp₁)
      obtain ⟨hq₂, _⟩ := mem_product.mp (mem_coe.mp hp₂)
      have hlt₁ : u₁ < v₁ ∧ v₁ < w₁ :=
        ⟨(mem_Ico.mp (mem_sigma.mp (mem_sigma.mp hq₁).2).2).2,
         (mem_Ico.mp (mem_sigma.mp (mem_sigma.mp hq₁).2).1).2⟩
      have hlt₂ : u₂ < v₂ ∧ v₂ < w₂ :=
        ⟨(mem_Ico.mp (mem_sigma.mp (mem_sigma.mp hq₂).2).2).2,
         (mem_Ico.mp (mem_sigma.mp (mem_sigma.mp hq₂).2).1).2⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [fMap, Prod.mk.injEq] at he
      all_goals try omega
      all_goals (obtain ⟨h1, h2, h3⟩ := he; subst_vars; rfl)
    have hsum_eq : ∑ q ∈ SortT, (term (q.2.2, q.1, q.2.1) + term (q.2.2, q.2.1, q.1) +
        term (q.2.1, q.1, q.2.2)) =
        ∑ p ∈ SortT ×ˢ (univ : Finset (Fin 3)), term (fMap p) := by
      rw [sum_product]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [Fin.sum_univ_three]; simp only [fMap]; ring
    rw [hsum_eq]
    calc ∑ p ∈ SortT ×ˢ (univ : Finset (Fin 3)), term (fMap p)
        = ∑ t ∈ (SortT ×ˢ (univ : Finset (Fin 3))).image fMap, term t := by
          rw [sum_image (fun x hx y hy he ↦ hinj hx hy he)]
      _ ≤ ∑ t ∈ Triples, term t := by
          refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp ht; exact hmaps hp) fun t ht _ ↦ ?_
          simp only [Triples, mem_filter, mem_product, mem_Icc] at ht
          exact (asymP_pos (by dsimp [val]; exact Int.cast_ne_zero.mpr (c.ha_signed_ne_zero ht.1.1.1 ht.1.2.1.1 ht.1.2.2.1))).le
  have hTriples_ub : ∑ t ∈ Triples, term t ≤
      (1 + Real.log (2 * (Nat.cast (c.a R) : ℝ))) + (1 / 4 : ℝ) * (1 + Real.log (Nat.cast (c.a R) : ℝ)) := by
    let PosT := Triples.filter fun t ↦ 0 < val t
    let NegT := Triples.filter fun t ↦ ¬ 0 < val t
    have hsp := sum_filter_add_sum_filter_not (s := Triples) (fun t ↦ 0 < val t) term
    rw [← hsp]
    have hpos_bd : ∑ t ∈ PosT, term t ≤ 1 + Real.log (2 * (Nat.cast (c.a R) : ℝ)) := by
      have hmaps : Set.MapsTo (fun t ↦ (val t).toNat) (↑PosT : Set _) (↑(Icc 1 (2 * c.a R)) : Set ℕ) := by
        intro t ht
        obtain ⟨hT, hvp⟩ := mem_filter.mp (mem_coe.mp ht)
        simp only [Triples, mem_filter, mem_product, mem_Icc] at hT
        have hi := c.ha_strict.monotone hT.1.1.2
        have hj := c.ha_strict.monotone hT.1.2.1.2
        have h1 : (1 : ℤ) ≤ val t := hvp
        have h2 : val t ≤ (2 * c.a R : ℕ) := by
          dsimp [val]; linarith [show (c.a t.1 : ℤ) ≤ c.a R from Int.ofNat_le.mpr hi,
            show (c.a t.2.1 : ℤ) ≤ c.a R from Int.ofNat_le.mpr hj,
            show (0 : ℤ) ≤ c.a t.2.2 from Int.natCast_nonneg _]
        have htn : ((val t).toNat : ℤ) = val t := Int.toNat_of_nonneg (by omega)
        rw [mem_coe, mem_Icc]; constructor
        · exact_mod_cast (show (1 : ℤ) ≤ (val t).toNat by omega)
        · exact_mod_cast (show ((val t).toNat : ℤ) ≤ (2 * c.a R : ℕ) by omega)
      have hinj : Set.InjOn (fun t ↦ (val t).toNat) (↑PosT : Set _) := by
        intro t₁ ht₁ t₂ ht₂ he
        obtain ⟨hT₁, hp₁⟩ := mem_filter.mp (mem_coe.mp ht₁)
        obtain ⟨hT₂, hp₂⟩ := mem_filter.mp (mem_coe.mp ht₂)
        simp only [Triples, mem_filter, mem_product, mem_Icc] at hT₁ hT₂
        have h1 : ((val t₁).toNat : ℤ) = val t₁ := Int.toNat_of_nonneg hp₁.le
        have h2 : ((val t₂).toNat : ℤ) = val t₂ := Int.toNat_of_nonneg hp₂.le
        have hv : val t₁ = val t₂ := by
          have he' : ((val t₁).toNat : ℤ) = ((val t₂).toNat : ℤ) := congrArg Nat.cast he
          linarith
        exact c.ha_signed_inj ⟨hT₁.1.1.1, hT₁.1.2.1.1, hT₁.1.2.2.1, hT₁.2.1, hT₁.2.2.1, hT₁.2.2.2⟩
          ⟨hT₂.1.1.1, hT₂.1.2.1.1, hT₂.1.2.2.1, hT₂.2.1, hT₂.2.2.1, hT₂.2.2.2⟩ hv
      calc ∑ t ∈ PosT, term t
          = ∑ t ∈ PosT, (1 : ℝ) / ((val t).toNat : ℝ) := by
            refine sum_congr rfl fun t ht ↦ ?_
            have hp : 0 < val t := (mem_filter.mp ht).2
            dsimp [term, asymP]
            rw [ite_eq_left (by exact_mod_cast hp)]
            congr 1; exact_mod_cast (Int.toNat_of_nonneg hp.le).symm
        _ = ∑ n ∈ PosT.image (fun t ↦ (val t).toNat), (1 : ℝ) / n := by
            rw [sum_image (fun x hx y hy he ↦ hinj hx hy he)]
        _ ≤ ∑ n ∈ Icc 1 (2 * c.a R), (1 : ℝ) / n :=
            sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
              obtain ⟨t, ht, rfl⟩ := mem_image.mp hn; exact hmaps ht) fun _ _ _ ↦ by positivity
        _ ≤ 1 + Real.log ((2 * c.a R : ℕ) : ℝ) :=
            sum_inv_Icc_upper (by have := c.ha_pos (show 1 ≤ R by have := c.hW₀_ge1; omega); omega)
        _ = 1 + Real.log (2 * (Nat.cast (c.a R) : ℝ)) := by push_cast; rfl
    have hneg_bd : ∑ t ∈ NegT, term t ≤ (1 / 4 : ℝ) * (1 + Real.log (Nat.cast (c.a R) : ℝ)) := by
      have hmaps : Set.MapsTo (fun t ↦ (-val t).toNat) (↑NegT : Set _) (↑(Icc 1 (c.a R)) : Set ℕ) := by
        intro t ht
        obtain ⟨hT, hnp⟩ := mem_filter.mp (mem_coe.mp ht)
        simp only [Triples, mem_filter, mem_product, mem_Icc] at hT
        have hnz := c.ha_signed_ne_zero hT.1.1.1 hT.1.2.1.1 hT.1.2.2.1
        have hk := c.ha_strict.monotone hT.1.2.2.2
        have h1 : (1 : ℤ) ≤ -val t := by dsimp [val] at hnp hnz ⊢; omega
        have h2 : -val t ≤ (c.a R : ℕ) := by
          dsimp [val]; linarith [show (c.a t.2.2 : ℤ) ≤ c.a R from Int.ofNat_le.mpr hk,
            show (0 : ℤ) ≤ c.a t.1 from Int.natCast_nonneg _,
            show (0 : ℤ) ≤ c.a t.2.1 from Int.natCast_nonneg _]
        have htn : ((-val t).toNat : ℤ) = -val t := Int.toNat_of_nonneg (by omega)
        rw [mem_coe, mem_Icc]; constructor
        · exact_mod_cast (show (1 : ℤ) ≤ (-val t).toNat by omega)
        · exact_mod_cast (show ((-val t).toNat : ℤ) ≤ (c.a R : ℕ) by omega)
      have hinj : Set.InjOn (fun t ↦ (-val t).toNat) (↑NegT : Set _) := by
        intro t₁ ht₁ t₂ ht₂ he
        obtain ⟨hT₁, hn₁⟩ := mem_filter.mp (mem_coe.mp ht₁)
        obtain ⟨hT₂, hn₂⟩ := mem_filter.mp (mem_coe.mp ht₂)
        simp only [Triples, mem_filter, mem_product, mem_Icc] at hT₁ hT₂
        have h1 : ((-val t₁).toNat : ℤ) = -val t₁ := Int.toNat_of_nonneg (by omega)
        have h2 : ((-val t₂).toNat : ℤ) = -val t₂ := Int.toNat_of_nonneg (by omega)
        have hv : val t₁ = val t₂ := by
          have he' : ((-val t₁).toNat : ℤ) = ((-val t₂).toNat : ℤ) := congrArg Nat.cast he
          linarith
        exact c.ha_signed_inj ⟨hT₁.1.1.1, hT₁.1.2.1.1, hT₁.1.2.2.1, hT₁.2.1, hT₁.2.2.1, hT₁.2.2.2⟩
          ⟨hT₂.1.1.1, hT₂.1.2.1.1, hT₂.1.2.2.1, hT₂.2.1, hT₂.2.2.1, hT₂.2.2.2⟩ hv
      calc ∑ t ∈ NegT, term t
          = (1 / 4 : ℝ) * ∑ t ∈ NegT, (1 : ℝ) / ((-val t).toNat : ℝ) := by
            rw [mul_sum]
            refine sum_congr rfl fun t ht ↦ ?_
            have hn : ¬ 0 < val t := (mem_filter.mp ht).2
            dsimp [term, asymP]
            rw [ite_eq_right (by exact_mod_cast hn)]
            have hneg_nn : 0 ≤ -val t := by omega
            have hcast : ((-val t).toNat : ℝ) = -(val t : ℝ) := by
              have htn : ((-val t).toNat : ℤ) = -val t := Int.toNat_of_nonneg hneg_nn
              exact_mod_cast htn
            rw [hcast]; ring
        _ = (1 / 4 : ℝ) * ∑ n ∈ NegT.image (fun t ↦ (-val t).toNat), (1 : ℝ) / n := by
            rw [sum_image (fun x hx y hy he ↦ hinj hx hy he)]
        _ ≤ (1 / 4 : ℝ) * ∑ n ∈ Icc 1 (c.a R), (1 : ℝ) / n :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                obtain ⟨t, ht, rfl⟩ := mem_image.mp hn; exact hmaps ht) fun _ _ _ ↦ by positivity)
              (by norm_num)
        _ ≤ (1 / 4 : ℝ) * (1 + Real.log (Nat.cast (c.a R) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_upper (c.ha_pos (show 1 ≤ R by have := c.hW₀_ge1; omega)))
              (by norm_num)
    linarith
  have haR_ub : (Nat.cast (c.a R) : ℝ) ≤ (R : ℝ) ^ 3 / c.m' ^ 3 := by
    have h1 := c.hb_le_cube (c.hW₀_ge_K₁.trans hR)
    exact (le_div_iff₀' (pow_pos c.hm'_pos 3)).mpr h1
  have haR_pos : (0 : ℝ) < (Nat.cast (c.a R) : ℝ) := Nat.cast_pos.mpr (c.ha_pos (show 1 ≤ R by have := c.hW₀_ge1; omega))
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (show 0 < R by have := c.hW₀_ge1; omega)
  have hlog_aR : Real.log (Nat.cast (c.a R) : ℝ) ≤ 3 * Real.log (R : ℝ) + 3 * Real.log (1 / c.m') := by
    have h1 := Real.log_le_log haR_pos haR_ub
    rw [Real.log_div (pow_pos hR_pos 3).ne' (pow_pos c.hm'_pos 3).ne',
      Real.log_pow, Real.log_pow] at h1
    have hinv : Real.log (1 / c.m') = -Real.log c.m' := by rw [one_div, Real.log_inv]
    push_cast at h1
    linarith
  have hlog_2aR : Real.log (2 * (Nat.cast (c.a R) : ℝ)) = Real.log 2 + Real.log (Nat.cast (c.a R) : ℝ) :=
    Real.log_mul (by norm_num) haR_pos.ne'
  have hlog_R : Real.log (R : ℝ) ≤ c.Hsum R + Real.log (c.W₀ : ℝ) := by
    have h1 := sum_inv_Icc_lower c.hW₀_ge1 hR
    have h2 : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 1) :=
      Real.log_le_log hR_pos (by linarith)
    dsimp [RankCtx.Hsum]
    linarith
  calc c.Total R ≤ (1 / c.m' ^ 3) * ∑ t ∈ Triples, term t := hT_le_Triples
    _ ≤ (1 / c.m' ^ 3) * ((1 + Real.log (2 * (Nat.cast (c.a R) : ℝ))) + (1 / 4 : ℝ) * (1 + Real.log (Nat.cast (c.a R) : ℝ))) :=
        mul_le_mul_of_nonneg_left hTriples_ub (div_nonneg zero_le_one (pow_nonneg c.hm'_pos.le 3))
    _ ≤ (15 / (4 * c.m' ^ 3)) * c.Hsum R + C_up := by
        dsimp [C_up]
        have hm3 : 0 < 1 / c.m' ^ 3 := div_pos one_pos (pow_pos c.hm'_pos 3)
        have : 1 + (Real.log 2 + Real.log (Nat.cast (c.a R) : ℝ)) + 1 / 4 * (1 + Real.log (Nat.cast (c.a R) : ℝ)) ≤
            15 / 4 * c.Hsum R +
              (5 / 4 + Real.log 2 + 5 / 4 * (3 * Real.log (1 / c.m') + 3 * Real.log (c.W₀ : ℝ))) := by
          linarith
        rw [hlog_2aR]
        have := mul_le_mul_of_nonneg_left this hm3.le
        have heq : 1 / c.m' ^ 3 * (15 / 4 * c.Hsum R) = 15 / (4 * c.m' ^ 3) * c.Hsum R := by ring
        linarith
    _ ≤ (15 / (4 * c.m' ^ 3)) * c.Hsum R + max C_up 0 := by linarith [le_max_left C_up 0]
-- Placeholder: assemble Section 2 + Section 3 lower bounds vs hTotal_ub
-- Wait: complete these two lower bounds right below!

private theorem rank_rect3 (c : RankCtx) (xa xb ya yb : ℚ) (hxa : 0 ≤ xa) (hxab : xa < xb) (hxy : xb ≤ ya)
    (hyab : ya < yb) (hyb : yb ≤ 1) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let dx : ℝ := (xb : ℝ) - xa
      let dy : ℝ := (yb : ℝ) - ya
      let Cx : ℝ := ((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * dx)
      let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
      let aR : ℝ := c.Gsum R / c.Hsum R
      dx * dy * (2 * p - aR) / (p ^ 2 * (1 + Cy - Cx)) * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ya yb w).erase w, ∑ u ∈ slice xa xb w,
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
  have hxb : xb ≤ 1 := hxy.trans (hyab.le.trans hyb)
  have hya : 0 ≤ ya := hxa.trans (hxab.le.trans hxy)
  obtain ⟨Cr, hCr, hr_s⟩ := rect_shift_all hxa hxab hxb hya hyab hyb c.hW₀_ge1 c.hg_bd
  let dx : ℝ := (xb : ℝ) - xa
  let dy : ℝ := (yb : ℝ) - ya
  let Cx : ℝ := ((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * dx)
  let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
  have hdx : 0 < dx := by dsimp [dx]; exact_mod_cast (sub_pos.mpr hxab)
  have hdy : 0 < dy := by dsimp [dy]; exact_mod_cast (sub_pos.mpr hyab)
  have hCx_le_Cy : Cx ≤ Cy := by
    have havg_x : Cx ≤ (xb : ℝ) ^ 3 := by
      dsimp [Cx, dx]; rw [div_le_iff₀ (by linarith)]
      have h1 : (xa : ℝ) ≤ xb := by exact_mod_cast hxab.le
      have h2 : (0 : ℝ) ≤ xa := by exact_mod_cast hxa
      have hxb_nn : (0 : ℝ) ≤ xb := h2.trans h1
      have hfac : (xb : ℝ) ^ 4 - (xa : ℝ) ^ 4 =
          ((xb : ℝ) - xa) * ((xb : ℝ) ^ 3 + (xb : ℝ) ^ 2 * xa + xb * (xa : ℝ) ^ 2 + (xa : ℝ) ^ 3) := by ring
      have hp1 : (xa : ℝ) ^ 3 ≤ (xb : ℝ) ^ 3 := pow_le_pow_left₀ h2 h1 3
      have hp2 : (xa : ℝ) ^ 2 ≤ (xb : ℝ) ^ 2 := pow_le_pow_left₀ h2 h1 2
      have hsum : (xb : ℝ) ^ 3 + (xb : ℝ) ^ 2 * xa + xb * (xa : ℝ) ^ 2 + (xa : ℝ) ^ 3 ≤ 4 * (xb : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (xb : ℝ)]
      rw [hfac]
      nlinarith [sub_nonneg.mpr h1]
    have havg_y : (ya : ℝ) ^ 3 ≤ Cy := by
      dsimp [Cy, dy]; rw [le_div_iff₀ (by linarith)]
      have h1 : (ya : ℝ) ≤ yb := by exact_mod_cast hyab.le
      have h2 : (0 : ℝ) ≤ ya := by exact_mod_cast hya
      have hyb_nn : (0 : ℝ) ≤ yb := h2.trans h1
      have hfac : (yb : ℝ) ^ 4 - (ya : ℝ) ^ 4 =
          ((yb : ℝ) - ya) * ((yb : ℝ) ^ 3 + (yb : ℝ) ^ 2 * ya + yb * (ya : ℝ) ^ 2 + (ya : ℝ) ^ 3) := by ring
      have hp1 : (ya : ℝ) ^ 3 ≤ (yb : ℝ) ^ 3 := pow_le_pow_left₀ h2 h1 3
      have hp2 : (ya : ℝ) ^ 2 ≤ (yb : ℝ) ^ 2 := pow_le_pow_left₀ h2 h1 2
      have hsum : 4 * (ya : ℝ) ^ 3 ≤ (yb : ℝ) ^ 3 + (yb : ℝ) ^ 2 * ya + yb * (ya : ℝ) ^ 2 + (ya : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (ya : ℝ)]
      rw [hfac]
      nlinarith [sub_nonneg.mpr h1]
    have hxy' : (xb : ℝ) ^ 3 ≤ (ya : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by exact_mod_cast (hxa.trans hxab.le)) (by exact_mod_cast hxy) 3
    linarith
  let M : ℝ := p * (1 + Cy - Cx)
  have hM : 0 < M := mul_pos hp (by linarith)
  refine ⟨(2 * M + 4) / M ^ 2 * (Cr + 2) + 4 * (M + 1) * c.K₁ / M ^ 2, by positivity, ?_⟩
  intro R hR
  dsimp only
  have hH_pos : 0 < c.Hsum R :=
    c.hH_pos hR
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hr_s R hR
  -- Lower-bound each (u, v, w) with u ≥ K₁ and v < w by reciprocal_tangent; drop u < K₁ (≥ 0)
  have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :
      (1 / (w : ℝ) ^ 3) * ∑ u ∈ slice xa xb w, ∑ v ∈ slice ya yb w,
        (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2 -
        (2 * M + 2) / M ^ 2 * (1 / (w : ℝ) ^ 2) -
        (2 * M + 2) / M ^ 2 * ((c.K₁ : ℝ) / (w : ℝ) ^ 2) ≤
      (1 / (w : ℝ) ^ 3) * ∑ v ∈ (slice ya yb w).erase w, ∑ u ∈ slice xa xb w,
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
    have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
    have hwK : c.K₁ ≤ w := c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hpt (u v : ℕ) (hu : u ∈ slice xa xb w) (hv : v ∈ (slice ya yb w).erase w) :
        (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2 -
          (if u < c.K₁ then (2 * M + 2) / M ^ 2 else 0) ≤
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
      have hv_mem := mem_erase.mp hv
      have hv_lt : v < w := lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp hv_mem.2).1).2 hv_mem.1
      have hu_lt : u < v := by
        have h1 : (u : ℝ) ≤ (xb : ℝ) * w := (mem_filter.mp hu).2.2
        have h2 : (ya : ℝ) * w < v := (mem_filter.mp hv_mem.2).2.1
        have h3 : (xb : ℝ) * w ≤ (ya : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hwp.le
        exact_mod_cast (h1.trans_lt (h3.trans_lt h2))
      have hden_pos : 0 < (c.b w + c.b v - c.b u) / (w : ℝ) ^ 3 := by
        apply div_pos _ (pow_pos hwp 3)
        have : (Nat.cast (c.a u) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict (hu_lt.trans hv_lt)
        have : (0 : ℝ) < Nat.cast (c.a v) := Nat.cast_pos.mpr (c.ha_pos (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1)
        dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
      by_cases huK : c.K₁ ≤ u
      · rw [ite_eq_right (not_lt.mpr huK), sub_zero]
        have hgw : c.g w = c.b w := ite_eq_left hwK
        have hgv : c.g v = c.b v := ite_eq_left (huK.trans hu_lt.le)
        have hgu : c.g u = c.b u := ite_eq_left huK
        rw [hgw, hgv, hgu]
        exact reciprocal_tangent hden_pos hM
      · rw [ite_eq_left (Nat.lt_of_not_ge huK)]
        have hpos_r : 0 < 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by positivity
        have hgu_nn : 0 ≤ c.g u / (w : ℝ) ^ 3 :=
          div_nonneg (c.hg_bd u (mem_Icc.mp (mem_filter.mp hu).1).1).1 (by positivity)
        have hgv_nn : 0 ≤ c.g v / (w : ℝ) ^ 3 :=
          div_nonneg (c.hg_bd v (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1).1 (by positivity)
        have hgw_nn : 0 ≤ c.g w / (w : ℝ) ^ 3 := div_nonneg (c.hg_bd w hw1).1 (by positivity)
        have hdiff_lb : -(2 : ℝ) ≤ -(c.g w + c.g v - c.g u) / (w : ℝ) ^ 3 := by
          have h1 : c.g w ≤ (w : ℝ) ^ 3 := (c.hg_bd w hw1).2
          have h2 : c.g v ≤ (w : ℝ) ^ 3 := (c.hg_bd v (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1).2.trans
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hv_lt.le) 3)
          have : (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3 ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith [(c.hg_bd u (mem_Icc.mp (mem_filter.mp hu).1).1).1]
          rw [neg_div]; linarith
        have hsub : (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2 - (2 * M + 2) / M ^ 2 ≤ 0 := by
          rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by
            have h1 : c.g w + c.g v - c.g u ≥ -((w : ℝ) ^ 3) := by
              linarith [(c.hg_bd w hw1).1, (c.hg_bd v (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1).1,
                (c.hg_bd u (mem_Icc.mp (mem_filter.mp hu).1).1).2.trans
                  (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hu_lt.trans hv_lt).le) 3)]
            have : -(c.g w + c.g v - c.g u) / (w : ℝ) ^ 3 ≤ 1 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            rw [neg_div] at this; linarith) (sq_nonneg M)
        linarith
    have hsum_pt := sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ hpt u v hu hv
    rw [sum_comm (s := (slice ya yb w).erase w)] at hsum_pt
    have hdrop_u : (1 / (w : ℝ) ^ 3) * ∑ u ∈ slice xa xb w, ∑ _v ∈ (slice ya yb w).erase w,
        (if u < c.K₁ then (2 * M + 2) / M ^ 2 else 0) ≤
        (2 * M + 2) / M ^ 2 * ((c.K₁ : ℝ) / (w : ℝ) ^ 2) := by
      have hc_u : ((slice xa xb w).filter (· < c.K₁)).card ≤ c.K₁ := by
        calc ((slice xa xb w).filter (· < c.K₁)).card ≤ (range c.K₁).card :=
              card_le_card fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2
          _ = c.K₁ := card_range _
      have hc_v : ((slice ya yb w).erase w).card ≤ w :=
        (card_erase_le).trans slice_card_le_w
      calc _ = (1 / (w : ℝ) ^ 3) * (((slice ya yb w).erase w).card : ℝ) *
            (((slice xa xb w).filter (· < c.K₁)).card : ℝ) * ((2 * M + 2) / M ^ 2) := by
            simp_rw [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 / (w : ℝ) ^ 3) * (w : ℝ) * (c.K₁ : ℝ) * ((2 * M + 2) / M ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hc_v) (by positivity))
                (by exact_mod_cast hc_u) (Nat.cast_nonneg _) (by positivity))
              (by positivity)
        _ = (2 * M + 2) / M ^ 2 * ((c.K₁ : ℝ) / (w : ℝ) ^ 2) := by field_simp [hwp.ne']
    have hdrop_v : (1 / (w : ℝ) ^ 3) * ∑ u ∈ slice xa xb w,
        ((∑ v ∈ slice ya yb w, (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2) -
         (∑ v ∈ (slice ya yb w).erase w, (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2)) ≤
        (2 * M + 2) / M ^ 2 * (1 / (w : ℝ) ^ 2) := by
      by_cases hmw : w ∈ slice ya yb w
      · have hsub_eq (u : ℕ) (hu : u ∈ slice xa xb w) :
            (∑ v ∈ slice ya yb w, (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2) -
            (∑ v ∈ (slice ya yb w).erase w, (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2) =
            (2 * M - (c.g w + c.g w - c.g u) / (w : ℝ) ^ 3) / M ^ 2 := by
          have := add_sum_erase (slice ya yb w)
            (fun v ↦ (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2) hmw
          linarith
        rw [sum_congr rfl hsub_eq]
        calc _ ≤ (1 / (w : ℝ) ^ 3) * ∑ _u ∈ slice xa xb w, (2 * M + 2) / M ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu ↦ ?_) (by positivity)
              apply div_le_div_of_nonneg_right _ (sq_nonneg M)
              have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
              have huw : (u : ℝ) ≤ w := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hu).1).2
              have hgu_le : c.g u ≤ (w : ℝ) ^ 3 :=
                (c.hg_bd u hu1).2.trans (pow_le_pow_left₀ (by positivity) huw 3)
              have hgw_nn : 0 ≤ c.g w := (c.hg_bd w hw1).1
              have : -(c.g w + c.g w - c.g u) / (w : ℝ) ^ 3 ≤ 1 := by
                rw [div_le_iff₀ (by positivity)]; linarith
              rw [neg_div] at this; linarith
          _ = (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((2 * M + 2) / M ^ 2) := by
              simp [mul_assoc]
          _ ≤ (1 / (w : ℝ) ^ 3) * (w : ℝ) * ((2 * M + 2) / M ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by exact_mod_cast slice_card_le_w) (by positivity)) (by positivity)
          _ = (2 * M + 2) / M ^ 2 * (1 / (w : ℝ) ^ 2) := by field_simp [hwp.ne']
      · simp [erase_eq_of_notMem hmw]; positivity
    have hsum_pt' := mul_le_mul_of_nonneg_left hsum_pt (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 3)
    simp_rw [sum_sub_distrib] at hsum_pt'
    rw [mul_sub] at hsum_pt'

    rw [sum_sub_distrib, mul_sub] at hdrop_v
    linarith
  -- Sum hw_lb over w ∈ Icc W₀ R and substitute hs1..hs4
  have htot := sum_le_sum hw_lb
  have hsum_lin : ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ u ∈ slice xa xb w, ∑ v ∈ slice ya yb w,
      (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2 =
      (2 / M) * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ((slice ya yb w).card : ℝ)) -
      (1 / M ^ 2) * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) -
      (1 / M ^ 2) * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) +
      (1 / M ^ 2) * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
        ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w hw ↦ ?_
    have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr (lt_of_lt_of_le (by have := c.hW₀_ge1; omega) (mem_Icc.mp hw).1)
    have hinner (u : ℕ) : ∑ v ∈ slice ya yb w, (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2 =
        ((slice ya yb w).card : ℝ) * ((2 * M - c.g w / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) / M ^ 2) -
        (1 / M ^ 2) * ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3 := by
      rw [mul_sum]
      have : ∑ v ∈ slice ya yb w, ((2 * M - c.g w / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) / M ^ 2 -
          1 / M ^ 2 * (c.g v / (w : ℝ) ^ 3)) =
          ∑ v ∈ slice ya yb w, (2 * M - (c.g w + c.g v - c.g u) / (w : ℝ) ^ 3) / M ^ 2 :=
        sum_congr rfl fun v _ ↦ by ring
      rw [← this, sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp_rw [hinner, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hsu : ∑ u ∈ slice xa xb w,
        ((slice ya yb w).card : ℝ) * ((2 * M - c.g w / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) / M ^ 2) =
        ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) *
          ((2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2) +
        ((slice ya yb w).card : ℝ) * (1 / M ^ 2) * ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3 := by
      have : ∑ u ∈ slice xa xb w,
          (((slice ya yb w).card : ℝ) * ((2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2) +
           ((slice ya yb w).card : ℝ) * (1 / M ^ 2) * (c.g u / (w : ℝ) ^ 3)) =
          ∑ u ∈ slice xa xb w,
          ((slice ya yb w).card : ℝ) * ((2 * M - c.g w / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) / M ^ 2) :=
        sum_congr rfl fun u _ ↦ by ring
      rw [← this, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    rw [hsu]
    have hmul_c (s : Finset ℕ) :
        ∑ x ∈ s, c.g x / (w : ℝ) ^ 3 = (w : ℝ) ^ (-3 : ℤ) * ∑ x ∈ s, c.g x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
      rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, div_eq_inv_mul]
    rw [hmul_c (slice xa xb w), hmul_c (slice ya yb w)]
    field_simp [hM.ne', hwp.ne']; ring
  have hmain_eq : dx * dy * (2 * p - c.Gsum R / c.Hsum R) / (p ^ 2 * (1 + Cy - Cx)) * c.Hsum R =
      (2 / M) * (dx * dy * c.Hsum R) - (1 / M ^ 2) * (dx * dy * c.Gsum R) -
      (1 / M ^ 2) * (dx * dy * Cy * c.Gsum R) + (1 / M ^ 2) * (dx * dy * Cx * c.Gsum R) := by
    dsimp [M]; field_simp [hp.ne', hH_pos.ne', (show 1 + Cy - Cx ≠ 0 by linarith)]; ring
  have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
  have hdrop_tot : ∑ w ∈ Icc c.W₀ R,
      ((2 * M + 2) / M ^ 2 * (1 / (w : ℝ) ^ 2) +
       (2 * M + 2) / M ^ 2 * ((c.K₁ : ℝ) / (w : ℝ) ^ 2)) ≤
      (2 * M + 2) / M ^ 2 * 2 + (2 * M + 2) / M ^ 2 * (2 * c.K₁) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hK_sum : ∑ w ∈ Icc c.W₀ R, (c.K₁ : ℝ) / (w : ℝ) ^ 2 ≤ 2 * c.K₁ := by
      rw [show ∑ w ∈ Icc c.W₀ R, (c.K₁ : ℝ) / (w : ℝ) ^ 2 =
        (c.K₁ : ℝ) * ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 by rw [mul_sum]; congr 1; ext; ring]
      exact (mul_le_mul_of_nonneg_left hsq2 (Nat.cast_nonneg (α := ℝ) c.K₁)).trans_eq (by ring)
    exact add_le_add (mul_le_mul_of_nonneg_left hsq2 (by positivity))
      (mul_le_mul_of_nonneg_left hK_sum (by positivity))
  have h1_lo := (abs_le.mp hs1).1
  have h2_hi := (abs_le.mp hs2).2
  have h3_lo := (abs_le.mp hs3).1
  have h4_hi := (abs_le.mp hs4).2
  have h2M : 0 ≤ 2 / M := by positivity
  have hM2 : 0 ≤ 1 / M ^ 2 := by positivity
  simp_rw [sum_sub_distrib] at htot
  have hbound_C : (2 / M) * Cr + (1 / M ^ 2) * Cr + (1 / M ^ 2) * Cr + (1 / M ^ 2) * Cr +
      ((2 * M + 2) / M ^ 2 * 2 + (2 * M + 2) / M ^ 2 * (2 * c.K₁)) ≤
      (2 * M + 4) / M ^ 2 * (Cr + 2) + 4 * (M + 1) * c.K₁ / M ^ 2 := by
    have h1 : (2 / M) * Cr + (1 / M ^ 2) * Cr + (1 / M ^ 2) * Cr + (1 / M ^ 2) * Cr =
        (2 * M + 3) / M ^ 2 * Cr := by field_simp [hM.ne']; ring
    have h2 : (2 * M + 2) / M ^ 2 * 2 = (4 * M + 4) / M ^ 2 := by ring
    have h3 : (2 * M + 2) / M ^ 2 * (2 * (c.K₁ : ℝ)) = 4 * (M + 1) * c.K₁ / M ^ 2 := by ring
    have h4 : (2 * M + 4) / M ^ 2 * (Cr + 2) = (2 * M + 4) / M ^ 2 * Cr + (4 * M + 8) / M ^ 2 := by ring
    rw [h1, h2, h3, h4]
    have h5 : (2 * M + 3) / M ^ 2 * Cr ≤ (2 * M + 4) / M ^ 2 * Cr :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (sq_nonneg M)) hCr
    have h6 : (4 * M + 4) / M ^ 2 ≤ (4 * M + 8) / M ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg M)
    linarith
  rw [sum_add_distrib] at hdrop_tot
  exact combine_rect3 hM htot hsum_lin hmain_eq hdrop_tot hbound_C h1_lo h2_hi h3_lo h4_hi
-- Helper: Term 3 on midpoint-split diagonal triangle u < v in (ya, yb], v < w

private theorem rank_diag3 (c : RankCtx) (ya yb : ℚ) (hya : 0 ≤ ya) (hyab : ya < yb) (hyb : yb ≤ 1) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let dy : ℝ := (yb : ℝ) - ya
      let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
      let aR : ℝ := c.Gsum R / c.Hsum R
      dy ^ 2 / 2 * (2 * p - aR) / (p ^ 2 * (1 + 2 * Cy)) * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ya yb w).erase w, ∑ u ∈ (slice ya yb w).filter (· < v),
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
  obtain ⟨Cr, hCr, hr_s⟩ := rect_shift_all hya hyab hyb hya hyab hyb c.hW₀_ge1 c.hg_bd
  let dy : ℝ := (yb : ℝ) - ya
  let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
  have hdy : 0 < dy := by dsimp [dy]; exact_mod_cast (sub_pos.mpr hyab)
  have hCy_nn : 0 ≤ Cy := by
    dsimp [Cy]
    have h1 : (ya : ℝ) ≤ yb := by exact_mod_cast hyab.le
    have h2 : (0 : ℝ) ≤ ya := by exact_mod_cast hya
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h2 h1 4)) (by linarith)
  let M : ℝ := p * (1 + 2 * Cy)
  have hM : 0 < M := mul_pos hp (by linarith)
  refine ⟨(1 / M + 3 / (2 * M ^ 2)) * Cr + 2 * (2 * c.K₁ + 3) / M, by positivity, ?_⟩
  intro R hR
  dsimp only
  have hH_pos : 0 < c.Hsum R :=
    c.hH_pos hR
  obtain ⟨hs1, hs2, _, hs4⟩ := hr_s R hR
  have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :
      (1 / M) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) * ((slice ya yb w).card : ℝ)) -
      (1 / (2 * M ^ 2)) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
        ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) -
      (1 / M ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
        ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
      (2 * (c.K₁ : ℝ) + 3) / M * (1 / (w : ℝ) ^ 2) ≤
      (1 / (w : ℝ) ^ 3) * ∑ v ∈ (slice ya yb w).erase w, ∑ u ∈ (slice ya yb w).filter (· < v),
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
    have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
    have hwK : c.K₁ ≤ w := c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    set S := slice ya yb w
    have hpt (v : ℕ) (hv : v ∈ S.erase w) (u : ℕ) (hu : u ∈ S.filter (· < v)) :
        (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2 - (if u < c.K₁ then 2 / M else 0) ≤
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
      have hv_mem := mem_erase.mp hv
      have hv_lt : v < w := lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp hv_mem.2).1).2 hv_mem.1
      have hu_lt : u < v := (mem_filter.mp hu).2
      have hu1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
      have hv1 := (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1
      have hden_pos : 0 < (c.b w + c.b v - c.b u) / (w : ℝ) ^ 3 := by
        apply div_pos _ (pow_pos hwp 3)
        have : (Nat.cast (c.a u) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict (hu_lt.trans hv_lt)
        have : (0 : ℝ) < Nat.cast (c.a v) := Nat.cast_pos.mpr (c.ha_pos hv1)
        dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
      by_cases huK : c.K₁ ≤ u
      · rw [ite_eq_right (not_lt.mpr huK), sub_zero]
        have hgw : c.g w = c.b w := ite_eq_left hwK
        have hgv : c.g v = c.b v := ite_eq_left (huK.trans hu_lt.le)
        have hgu : c.g u = c.b u := ite_eq_left huK
        have htan := reciprocal_tangent hden_pos hM
        rw [hgw, hgv, hgu]
        have hle : (2 * M - (c.b w + c.b v + c.b u) / (w : ℝ) ^ 3) / M ^ 2 ≤
            (2 * M - (c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) / M ^ 2 :=
          div_le_div_of_nonneg_right
            (by
              have hbu : 0 ≤ c.b u / (w : ℝ) ^ 3 := div_nonneg (c.hb_nonneg u) (pow_pos hwp 3).le
              rw [show (c.b w + c.b v + c.b u) / (w : ℝ) ^ 3 =
                  (c.b w + c.b v - c.b u) / (w : ℝ) ^ 3 + 2 * (c.b u / (w : ℝ) ^ 3) by ring]
              linarith) (sq_nonneg M)
        exact hle.trans htan
      · rw [ite_eq_left (Nat.lt_of_not_ge huK)]
        have hpos_r : 0 < 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by positivity
        have hnn : 0 ≤ (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3 :=
          div_nonneg (add_nonneg (add_nonneg (c.hg_bd w hw1).1 (c.hg_bd v hv1).1) (c.hg_bd u hu1).1)
            (by positivity)
        have hsub : (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2 - 2 / M ≤ 0 := by
          rw [show (2 : ℝ) / M = 2 * M / M ^ 2 by field_simp [hM.ne'], ← sub_div]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg M)
        linarith
    have hsum_er := sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ hpt v hv u hu
    simp_rw [sum_sub_distrib] at hsum_er
    have hdrop_u : ∑ v ∈ S.erase w, ∑ u ∈ S.filter (· < v), (if u < c.K₁ then (2 : ℝ) / M else 0) ≤
        2 * (c.K₁ : ℝ) / M * w := by
      calc _ ≤ ∑ _v ∈ S.erase w, ∑ u ∈ range c.K₁, (2 : ℝ) / M := by
            refine sum_le_sum fun v _ ↦ ?_
            rw [← sum_filter]
            exact sum_le_sum_of_subset_of_nonneg
              (fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2) fun _ _ _ ↦ by positivity
        _ = ((S.erase w).card : ℝ) * ((c.K₁ : ℝ) * (2 / M)) := by simp
        _ ≤ (w : ℝ) * ((c.K₁ : ℝ) * (2 / M)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (card_erase_le.trans slice_card_le_w)) (by positivity)
        _ = 2 * (c.K₁ : ℝ) / M * w := by ring
    have hdrop_v : (∑ v ∈ S, ∑ u ∈ S.filter (· < v),
          (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2) -
        (∑ v ∈ S.erase w, ∑ u ∈ S.filter (· < v),
          (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2) ≤ (2 / M) * w := by
      by_cases hmw : w ∈ S
      · have heq := add_sum_erase S (fun v ↦ ∑ u ∈ S.filter (· < v),
          (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2) hmw
        have hdiff_eq : (∑ v ∈ S, ∑ u ∈ S.filter (· < v),
              (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2) -
            (∑ v ∈ S.erase w, ∑ u ∈ S.filter (· < v),
              (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2) =
            ∑ u ∈ S.filter (· < w),
              (2 * M - (c.g w + c.g w + c.g u) / (w : ℝ) ^ 3) / M ^ 2 := by linarith
        rw [hdiff_eq]
        calc _ ≤ ∑ _u ∈ S.filter (· < w), (2 / M) := by
              refine sum_le_sum fun u hu ↦ ?_
              have hu1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
              have hnn : 0 ≤ (c.g w + c.g w + c.g u) / (w : ℝ) ^ 3 :=
                div_nonneg (add_nonneg (add_nonneg (c.hg_bd w hw1).1 (c.hg_bd w hw1).1)
                  (c.hg_bd u hu1).1) (by positivity)
              rw [show (2 : ℝ) / M = 2 * M / M ^ 2 by field_simp [hM.ne']]
              exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg M)
          _ = ((S.filter (· < w)).card : ℝ) * (2 / M) := by simp
          _ ≤ (w : ℝ) * (2 / M) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast ((card_filter_le ..).trans slice_card_le_w)) (by positivity)
          _ = (2 / M) * w := by ring
      · rw [erase_eq_of_notMem hmw, sub_self]; positivity
    have hcnt := two_mul_sum_lt_add_diag S (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hcnt
    have hguv := two_mul_sum_lt_add_diag S (fun u v ↦ c.g v / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3)
      (fun u v ↦ by ring)
    have hguv_rhs : ∑ v ∈ S, ∑ u ∈ S, (c.g v / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) =
        2 * (S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3 := by
      have h1 : ∑ v ∈ S, ∑ u ∈ S, (c.g v / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) =
          (∑ v ∈ S, (S.card : ℝ) * (c.g v / (w : ℝ) ^ 3)) +
          (∑ _v ∈ S, ∑ u ∈ S, c.g u / (w : ℝ) ^ 3) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ ↦ by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      rw [h1, ← mul_sum, sum_const, nsmul_eq_mul]; ring
    have hguv_diag_nn : 0 ≤ ∑ v ∈ S, (c.g v / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3) :=
      sum_nonneg fun v hv ↦ by
        have := (c.hg_bd v (mem_Icc.mp (mem_filter.mp hv).1).1).1; positivity
    have hguv_le : ∑ v ∈ S, ∑ u ∈ S.filter (· < v), (c.g v / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) ≤
        (S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3 := by linarith
    have hfull : (2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2 * ((S.card : ℝ) ^ 2 / 2) -
        (1 / M ^ 2) * ((S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3) - (1 / M) * w ≤
        ∑ v ∈ S, ∑ u ∈ S.filter (· < v),
          (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2 := by
      have heq_f : ∑ v ∈ S, ∑ u ∈ S.filter (· < v),
          (2 * M - (c.g w + c.g v + c.g u) / (w : ℝ) ^ 3) / M ^ 2 =
          (2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2 *
            (∑ v ∈ S, ∑ _u ∈ S.filter (· < v), (1 : ℝ)) -
          (1 / M ^ 2) * ∑ v ∈ S, ∑ u ∈ S.filter (· < v),
            (c.g v / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) := by
        simp_rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ by ring
      rw [heq_f]
      have hpair_eq : ∑ v ∈ S, ∑ _u ∈ S.filter (· < v), (1 : ℝ) =
          ((S.card : ℝ) ^ 2 - S.card) / 2 := by
        have : 2 * ∑ v ∈ S, ∑ _u ∈ S.filter (· < v), (1 : ℝ) = (S.card : ℝ) ^ 2 - S.card := by
          simp only [sum_const, nsmul_eq_mul, mul_one] at hcnt ⊢; linarith
        linarith
      rw [hpair_eq]
      have hsc : (S.card : ℝ) ≤ w := by exact_mod_cast slice_card_le_w
      have hcoeff : (2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2 ≤ 2 / M := by
        rw [show (2 : ℝ) / M = 2 * M / M ^ 2 by field_simp [hM.ne']]
        exact div_le_div_of_nonneg_right
          (by have := div_nonneg (c.hg_bd w hw1).1 (pow_pos hwp 3).le; linarith) (sq_nonneg M)
      have hsub_bd : (2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2 * ((S.card : ℝ) / 2) ≤ (1 / M) * w := by
        have := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ (S.card : ℝ) / 2)
        have : (2 / M) * ((S.card : ℝ) / 2) = (1 / M) * S.card := by ring
        nlinarith [show 0 ≤ 1 / M by positivity]
      have h2 : (1 / M ^ 2) * ∑ v ∈ S, ∑ u ∈ S.filter (· < v),
          (c.g v / (w : ℝ) ^ 3 + c.g u / (w : ℝ) ^ 3) ≤
          (1 / M ^ 2) * ((S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hguv_le (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show
      (2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2 * ((S.card : ℝ) ^ 2 / 2) -
      (1 / M ^ 2) * ((S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3) -
      (2 * (c.K₁ : ℝ) + 3) / M * w ≤
      ∑ v ∈ S.erase w, ∑ u ∈ S.filter (· < v), 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) by
        have hK : (2 * (c.K₁ : ℝ) + 3) / M * w = 1 / M * w + 2 / M * w + 2 * (c.K₁ : ℝ) / M * w := by ring
        linarith [hfull, hdrop_v, hsum_er, hdrop_u, hK]) (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 3)
    have hrew : (1 / (w : ℝ) ^ 3) * ((2 * M - c.g w / (w : ℝ) ^ 3) / M ^ 2 * ((S.card : ℝ) ^ 2 / 2) -
        (1 / M ^ 2) * ((S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3) -
        (2 * (c.K₁ : ℝ) + 3) / M * w) =
        (1 / M) * ((1 / (w : ℝ) ^ 3) * (S.card : ℝ) * (S.card : ℝ)) -
        (1 / (2 * M ^ 2)) * ((1 / (w : ℝ) ^ 3) * (S.card : ℝ) * (S.card : ℝ) *
          (c.g w / (w : ℝ) ^ 3)) -
        (1 / M ^ 2) * ((1 / (w : ℝ) ^ 3) * (S.card : ℝ) * ∑ v ∈ S, c.g v / (w : ℝ) ^ 3) -
        (2 * (c.K₁ : ℝ) + 3) / M * (1 / (w : ℝ) ^ 2) := by
      field_simp [hwp.ne', hM.ne']
    linarith
  have htot := sum_le_sum hw_lb
  simp_rw [sum_sub_distrib, ← mul_sum] at htot
  have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
  have h1_lo := (abs_le.mp hs1).1
  have h2_hi := (abs_le.mp hs2).2
  have h4_hi := (abs_le.mp hs4).2
  have hmain_eq : dy ^ 2 / 2 * (2 * p - c.Gsum R / c.Hsum R) / (p ^ 2 * (1 + 2 * Cy)) * c.Hsum R =
      (1 / M) * (dy * dy * c.Hsum R) - (1 / (2 * M ^ 2)) * (dy * dy * c.Gsum R) -
      (1 / M ^ 2) * (dy * dy * Cy * c.Gsum R) := by
    dsimp [M]; field_simp [hp.ne', hH_pos.ne', (show 1 + 2 * Cy ≠ 0 by linarith)]; ring
  dsimp only [dy, Cy, RankCtx.Hsum, RankCtx.Gsum] at hmain_eq ⊢
  have hC_eq : (1 / M + 3 / (2 * M ^ 2)) * Cr =
      (1 / M) * Cr + (1 / (2 * M ^ 2)) * Cr + (1 / M ^ 2) * Cr := by ring
  have h1' := mul_le_mul_of_nonneg_left h1_lo (by positivity : (0 : ℝ) ≤ 1 / M)
  have h2' := mul_le_mul_of_nonneg_left h2_hi (by positivity : (0 : ℝ) ≤ 1 / (2 * M ^ 2))
  have h4' := mul_le_mul_of_nonneg_left h4_hi (by positivity : (0 : ℝ) ≤ 1 / M ^ 2)
  have hsq' := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ (2 * (c.K₁ : ℝ) + 3) / M)
  rw [mul_sub] at h1' h2' h4'
  have hsq_eq : (2 * (c.K₁ : ℝ) + 3) / M * 2 = 2 * (2 * (c.K₁ : ℝ) + 3) / M := by ring
  linarith [htot, hmain_eq, hC_eq, h1', h2', h4', hsq', hsq_eq]
-- Helper: Term 1 on diagonal triangle u < v in (ya, yb], yb < 1

private theorem rank_diag1 (c : RankCtx) (ya yb : ℚ) (hya : 0 ≤ ya) (hyab : ya < yb) (hyb : yb < 1) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let dy : ℝ := (yb : ℝ) - ya
      let aR : ℝ := c.Gsum R / c.Hsum R
      dy ^ 2 / 2 * (2 * p - aR) / p ^ 2 * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ya yb w, ∑ u ∈ (slice ya yb w).filter (· < v),
            1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
  obtain ⟨Cr, hCr, hr_s⟩ := rect_shift_all hya hyab hyb.le hya hyab hyb.le c.hW₀_ge1 c.hg_bd
  let dy : ℝ := (yb : ℝ) - ya
  refine ⟨(1 / p + 1 / (2 * p ^ 2)) * Cr + 2 / p, by positivity, ?_⟩
  intro R hR
  dsimp only
  have hH_pos : 0 < c.Hsum R :=
    c.hH_pos hR
  obtain ⟨hs1, hs2, _, _⟩ := hr_s R hR
  have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :
      (1 / p) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) * ((slice ya yb w).card : ℝ)) -
      (1 / (2 * p ^ 2)) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
        ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) -
      (1 / p) * (1 / (w : ℝ) ^ 2) ≤
      (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ (slice ya yb w).filter (· < v),
        1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
    have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
    have hwK : c.K₁ ≤ w := c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    set S := slice ya yb w
    have hpt (v : ℕ) (hv : v ∈ S) (u : ℕ) (hu : u ∈ S.filter (· < v)) :
        (2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 ≤ 1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
      have hv_lt : v < w := by
        have h1 : (v : ℝ) ≤ (yb : ℝ) * w := (mem_filter.mp hv).2.2
        have h2 : (yb : ℝ) < 1 := by exact_mod_cast hyb
        exact_mod_cast (show (v : ℝ) < w by nlinarith)
      have hu_lt : u < v := (mem_filter.mp hu).2
      have hu1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
      have hden_pos : 0 < (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 := by
        apply div_pos _ (pow_pos hwp 3)
        have : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict hv_lt
        have : (0 : ℝ) < Nat.cast (c.a u) := Nat.cast_pos.mpr (c.ha_pos hu1)
        dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
      have hle_gw : (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 ≤ c.g w / (w : ℝ) ^ 3 := by
        rw [show c.g w = c.b w from ite_eq_left hwK]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (Nat.cast (c.a u) : ℝ) < (Nat.cast (c.a v) : ℝ) := by exact_mod_cast c.ha_strict hu_lt
        dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
      have hgw_pos : 0 < c.g w / (w : ℝ) ^ 3 := hden_pos.trans_le hle_gw
      exact (reciprocal_tangent hgw_pos hp).trans (one_div_le_one_div_of_le hden_pos hle_gw)
    have hsum_pt := sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ hpt v hv u hu
    have hcnt := two_mul_sum_lt_add_diag S (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hcnt
    have hpair : ∑ v ∈ S, ∑ _u ∈ S.filter (· < v), (1 : ℝ) = ((S.card : ℝ) ^ 2 - S.card) / 2 := by
      have : 2 * ∑ v ∈ S, ∑ _u ∈ S.filter (· < v), (1 : ℝ) = (S.card : ℝ) ^ 2 - S.card := by
        simp only [sum_const, nsmul_eq_mul, mul_one] at hcnt ⊢; linarith
      linarith
    have hLHS_eq : ∑ v ∈ S, ∑ _u ∈ S.filter (· < v), (2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 =
        (2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 * (((S.card : ℝ) ^ 2 - S.card) / 2) := by
      rw [← hpair]
      simp_rw [sum_const, nsmul_eq_mul, mul_one, ← sum_mul]
      ring
    rw [hLHS_eq] at hsum_pt
    have hcoeff : (2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 ≤ 2 / p := by
      rw [show (2 : ℝ) / p = 2 * p / p ^ 2 by field_simp [hp.ne']]
      exact div_le_div_of_nonneg_right
        (by have := div_nonneg (c.hg_bd w hw1).1 (pow_pos hwp 3).le; linarith) (sq_nonneg p)
    have hsc : (S.card : ℝ) ≤ w := by exact_mod_cast slice_card_le_w
    have hsub : (2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 * ((S.card : ℝ) / 2) ≤ (1 / p) * w := by
      have := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ (S.card : ℝ) / 2)
      have : (2 / p) * ((S.card : ℝ) / 2) = (1 / p) * S.card := by ring
      nlinarith [show 0 ≤ 1 / p by positivity]
    have hmul := mul_le_mul_of_nonneg_left (show
      (2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 * ((S.card : ℝ) ^ 2 / 2) - (1 / p) * w ≤
      ∑ v ∈ S, ∑ u ∈ S.filter (· < v), 1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) by linarith)
      (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 3)
    have hrew : (1 / (w : ℝ) ^ 3) *
        ((2 * p - c.g w / (w : ℝ) ^ 3) / p ^ 2 * ((S.card : ℝ) ^ 2 / 2) - (1 / p) * w) =
        (1 / p) * ((1 / (w : ℝ) ^ 3) * (S.card : ℝ) * (S.card : ℝ)) -
        (1 / (2 * p ^ 2)) * ((1 / (w : ℝ) ^ 3) * (S.card : ℝ) * (S.card : ℝ) *
          (c.g w / (w : ℝ) ^ 3)) -
        (1 / p) * (1 / (w : ℝ) ^ 2) := by
      field_simp [hwp.ne', hp.ne']
    linarith
  have htot := sum_le_sum hw_lb
  simp_rw [sum_sub_distrib, ← mul_sum] at htot
  have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
  have h1_lo := (abs_le.mp hs1).1
  have h2_hi := (abs_le.mp hs2).2
  have hmain_eq : dy ^ 2 / 2 * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R =
      (1 / p) * (dy * dy * c.Hsum R) - (1 / (2 * p ^ 2)) * (dy * dy * c.Gsum R) := by
    field_simp [hp.ne', hH_pos.ne']
  dsimp only [dy, RankCtx.Hsum, RankCtx.Gsum] at hmain_eq ⊢
  have hC_eq : (1 / p + 1 / (2 * p ^ 2)) * Cr = (1 / p) * Cr + (1 / (2 * p ^ 2)) * Cr := by ring
  have h1' := mul_le_mul_of_nonneg_left h1_lo (by positivity : (0 : ℝ) ≤ 1 / p)
  have h2' := mul_le_mul_of_nonneg_left h2_hi (by positivity : (0 : ℝ) ≤ 1 / (2 * p ^ 2))
  have hsq' := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [mul_sub] at h1' h2'
  have hsq_eq : 1 / p * 2 = 2 / p := by ring
  linarith [htot, hmain_eq, hC_eq, h1', h2', hsq', hsq_eq]
-- Helper: Term 1 + Term 2 on a quadtree leaf rectangle (i/N, (i+1)/N] × (j/N, (j+1)/N]

private theorem rank_rect12_t1 (c : RankCtx) (N i j P : ℕ) (hN : 1 ≤ N) (hij : i < j)
    (hjN : ((j + 1 : ℕ) : ℚ) / N ≤ 23 / 25) (hP : 0 < P) :
    let p : ℝ := (P : ℝ) / 1000
    let xa : ℚ := (i : ℚ) / N
    let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
    let ya : ℚ := (j : ℚ) / N
    let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ R : ℕ, c.W₀ ≤ R →
      leafInvReal N i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C1 ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
            1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
  let xa : ℚ := (i : ℚ) / N
  let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
  let ya : ℚ := (j : ℚ) / N
  let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxa : 0 ≤ xa := by dsimp [xa]; positivity
  have hxab : xa < xb := by
    dsimp [xa, xb]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hNq
  have hxy : xb ≤ ya := by
    dsimp [xb, ya]; exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNq.le
  have hyab : ya < yb := by
    dsimp [ya, yb]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hNq
  have hyb_lt : yb < 1 := lt_of_le_of_lt hjN (by norm_num)
  have hxb : xb ≤ 1 := hxy.trans (hyab.le.trans hyb_lt.le)
  have hya : 0 ≤ ya := hxa.trans (hxab.le.trans hxy)
  obtain ⟨Cr, hCr, hr_s⟩ := rect_shift_all hxa hxab hxb hya hyab hyb_lt.le c.hW₀_ge1 c.hg_bd
  obtain ⟨Ci, hCi, hi_s⟩ := rect_shift_all hxa hxab hxb hya hyab hyb_lt.le c.hW₀_ge1
    (g := fun u ↦ (u : ℝ) ^ 3) (fun u _ ↦ ⟨by positivity, le_rfl⟩)
  let p : ℝ := (P : ℝ) / 1000
  have hp : 0 < p := by dsimp [p]; positivity
  let dx : ℝ := (xb : ℝ) - xa
  let dy : ℝ := (yb : ℝ) - ya
  let Cx : ℝ := ((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * dx)
  let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
  have hdx_eq : dx = 1 / (N : ℝ) := by dsimp [dx, xa, xb]; push_cast; field_simp [hNr.ne']; ring
  have hdy_eq : dy = 1 / (N : ℝ) := by dsimp [dy, ya, yb]; push_cast; field_simp [hNr.ne']; ring
  let D : ℕ := 4 * N ^ 3
  let CxN : ℕ := (i + 1) ^ 4 - i ^ 4
  let CyN : ℕ := (j + 1) ^ 4 - j ^ 4
  have hCx_eq : Cx = (CxN : ℝ) / (D : ℝ) := by
    dsimp [Cx, CxN, D]; rw [hdx_eq]
    dsimp [xa, xb]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
    push_cast; field_simp [hNr.ne']
  have hCy_eq : Cy = (CyN : ℝ) / (D : ℝ) := by
    dsimp [Cy, CyN, D]; rw [hdy_eq]
    dsimp [ya, yb]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
    push_cast; field_simp [hNr.ne']
  have hCx_nn : 0 ≤ Cx := by rw [hCx_eq]; positivity
  have hCy_lt1 : Cy < 1 := by
    have havg : Cy ≤ (yb : ℝ) ^ 3 :=
      pow4_avg_le_cube (by exact_mod_cast hya) (by exact_mod_cast hyab)
    have hy3 : (yb : ℝ) ^ 3 < 1 := by
      have : (yb : ℝ) < 1 := by exact_mod_cast hyb_lt
      have : (0 : ℝ) ≤ yb := by exact_mod_cast (hya.trans hyab.le)
      nlinarith [sq_nonneg (yb : ℝ)]
    linarith
  let M1 : ℝ := p * (1 - Cy + Cx)
  have hM1 : 0 < M1 := mul_pos hp (by linarith)
  -- Term 1 lower bound
  refine ⟨(2 / M1 + 3 / M1 ^ 2) * Cr + 4 * c.K₁ / M1, by positivity, ?_⟩
  intro R hR
  have hH_pos : 0 < c.Hsum R :=
    c.hH_pos hR
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hr_s R hR
  have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :
      (2 / M1) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ)) -
      (1 / M1 ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
      (1 / M1 ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
      (1 / M1 ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
        ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) -
      (2 * (c.K₁ : ℝ) / M1) * (1 / (w : ℝ) ^ 2) ≤
      (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
    have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
    have hwK : c.K₁ ≤ w := c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hpt (v : ℕ) (hv : v ∈ slice ya yb w) (u : ℕ) (hu : u ∈ slice xa xb w) :
        (2 * M1 - (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3) / M1 ^ 2 - (if u < c.K₁ then 2 / M1 else 0) ≤
        1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
      have hv_lt : v < w := by
        have h1 : (v : ℝ) ≤ (yb : ℝ) * w := (mem_filter.mp hv).2.2
        have h2 : (yb : ℝ) < 1 := by exact_mod_cast hyb_lt
        exact_mod_cast (show (v : ℝ) < w by nlinarith)
      have hu_lt : u < v := by
        have h1 : (u : ℝ) ≤ (xb : ℝ) * w := (mem_filter.mp hu).2.2
        have h2 : (ya : ℝ) * w < v := (mem_filter.mp hv).2.1
        have h3 : (xb : ℝ) * w ≤ (ya : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hwp.le
        exact_mod_cast (h1.trans_lt (h3.trans_lt h2))
      have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
      have hden_pos : 0 < (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 := by
        apply div_pos _ (pow_pos hwp 3)
        have : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict hv_lt
        have : (0 : ℝ) < Nat.cast (c.a u) := Nat.cast_pos.mpr (c.ha_pos hu1)
        dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
      by_cases huK : c.K₁ ≤ u
      · rw [ite_eq_right (not_lt.mpr huK), sub_zero]
        rw [show c.g w = c.b w from ite_eq_left hwK,
            show c.g v = c.b v from ite_eq_left (huK.trans hu_lt.le),
            show c.g u = c.b u from ite_eq_left huK]
        exact reciprocal_tangent hden_pos hM1
      · rw [ite_eq_left (Nat.lt_of_not_ge huK)]
        have hgv_le_gw : c.g v ≤ c.g w := by
          have hgw_eq : c.g w = c.b w := ite_eq_left hwK
          rw [hgw_eq]; dsimp [RankCtx.g]; split_ifs with hvK
          · have : (Nat.cast (c.a v) : ℝ) ≤ (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict.monotone hv_lt.le
            dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
          · exact c.hb_nonneg w
        have hnn : 0 ≤ (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3 :=
          div_nonneg (by linarith [(c.hg_bd u hu1).1]) (by positivity)
        have hsub : (2 * M1 - (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3) / M1 ^ 2 - 2 / M1 ≤ 0 := by
          rw [show (2 : ℝ) / M1 = 2 * M1 / M1 ^ 2 by field_simp [hM1.ne'], ← sub_div]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg M1)
        have hpos_r : 0 < 1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by positivity
        linarith
    have hsum_pt := sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ hpt v hv u hu
    simp_rw [sum_sub_distrib] at hsum_pt
    have hdrop : ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        (if u < c.K₁ then (2 : ℝ) / M1 else 0) ≤ 2 * (c.K₁ : ℝ) / M1 * w := by
      calc _ ≤ ∑ _v ∈ slice ya yb w, ∑ _u ∈ range c.K₁, (2 : ℝ) / M1 := by
            refine sum_le_sum fun v _ ↦ ?_
            rw [← sum_filter]
            exact sum_le_sum_of_subset_of_nonneg
              (fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2) fun _ _ _ ↦ by positivity
        _ = ((slice ya yb w).card : ℝ) * ((c.K₁ : ℝ) * (2 / M1)) := by simp
        _ ≤ (w : ℝ) * ((c.K₁ : ℝ) * (2 / M1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast slice_card_le_w) (by positivity)
        _ = 2 * (c.K₁ : ℝ) / M1 * w := by ring
    have hmul := mul_le_mul_of_nonneg_left (show
      (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        (2 * M1 - (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3) / M1 ^ 2) - 2 * (c.K₁ : ℝ) / M1 * w ≤
      ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w, 1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) by
        linarith) (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 3)
    have hrew : (1 / (w : ℝ) ^ 3) * (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        (2 * M1 - (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3) / M1 ^ 2) =
        (2 / M1) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ)) -
        (1 / M1 ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
        (1 / M1 ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
        (1 / M1 ^ 2) * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
          ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) := by
      have hin (v : ℕ) : ∑ u ∈ slice xa xb w,
          (2 * M1 - (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3) / M1 ^ 2 =
          ((slice xa xb w).card : ℝ) * ((2 * M1 - c.g w / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3) / M1 ^ 2) -
          (1 / M1 ^ 2) * ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3 := by
        rw [mul_sum]
        have : ∑ u ∈ slice xa xb w,
            ((2 * M1 - c.g w / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3) / M1 ^ 2 -
              1 / M1 ^ 2 * (c.g u / (w : ℝ) ^ 3)) =
            ∑ u ∈ slice xa xb w, (2 * M1 - (c.g w - c.g v + c.g u) / (w : ℝ) ^ 3) / M1 ^ 2 :=
          sum_congr rfl fun u _ ↦ by ring
        rw [← this, sum_sub_distrib, sum_const, nsmul_eq_mul]
      simp_rw [hin, sum_sub_distrib, sum_const, nsmul_eq_mul]
      have hsv : ∑ v ∈ slice ya yb w,
          ((slice xa xb w).card : ℝ) * ((2 * M1 - c.g w / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3) / M1 ^ 2) =
          ((slice ya yb w).card : ℝ) * ((slice xa xb w).card : ℝ) *
            ((2 * M1 - c.g w / (w : ℝ) ^ 3) / M1 ^ 2) +
          ((slice xa xb w).card : ℝ) * (1 / M1 ^ 2) * ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3 := by
        have : ∑ v ∈ slice ya yb w,
            (((slice xa xb w).card : ℝ) * ((2 * M1 - c.g w / (w : ℝ) ^ 3) / M1 ^ 2) +
              ((slice xa xb w).card : ℝ) * (1 / M1 ^ 2) * (c.g v / (w : ℝ) ^ 3)) =
            ∑ v ∈ slice ya yb w,
            ((slice xa xb w).card : ℝ) * ((2 * M1 - c.g w / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3) / M1 ^ 2) :=
          sum_congr rfl fun v _ ↦ by ring
        rw [← this, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
      rw [hsv]; field_simp [hM1.ne']
    have hker : (1 / (w : ℝ) ^ 3) * (2 * (c.K₁ : ℝ) / M1 * w) =
        (2 * (c.K₁ : ℝ) / M1) * (1 / (w : ℝ) ^ 2) := by field_simp [hwp.ne']
    linarith
  have htot := sum_le_sum hw_lb
  simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at htot
  have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
  have h1_lo := (abs_le.mp hs1).1
  have h2_hi := (abs_le.mp hs2).2
  have h3_hi := (abs_le.mp hs3).2
  have h4_lo := (abs_le.mp hs4).1
  have hleaf_eq : leafInvReal N i j = dx * dy / (1 - Cy + Cx) := by
    unfold leafInvReal
    rw [hdx_eq, hdy_eq, hCx_eq, hCy_eq]
    have hDcast : (D : ℝ) = 4 * (N : ℝ) ^ 3 := by dsimp [D]; push_cast; rfl
    have hCx_c : (CxN : ℝ) = ((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4 := by
      dsimp [CxN]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]; push_cast; rfl
    have hCy_c : (CyN : ℝ) = ((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4 := by
      dsimp [CyN]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]; push_cast; rfl
    have hDpos : (0 : ℝ) < 4 * (N : ℝ) ^ 3 := by positivity
    rw [hDcast, hCx_c, hCy_c]
    field_simp [hNr.ne', hDpos.ne', (show 1 - Cy + Cx ≠ 0 by linarith)]
  have hmain_eq : leafInvReal N i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R =
      (2 / M1) * (dx * dy * c.Hsum R) - (1 / M1 ^ 2) * (dx * dy * c.Gsum R) +
      (1 / M1 ^ 2) * (dx * dy * Cy * c.Gsum R) - (1 / M1 ^ 2) * (dx * dy * Cx * c.Gsum R) := by
    rw [hleaf_eq]; dsimp [M1]
    field_simp [hp.ne', hH_pos.ne', (show 1 - Cy + Cx ≠ 0 by linarith)]; ring
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at htot
  exact combine_t1 hM1 (Nat.cast_nonneg c.K₁) htot hmain_eq h1_lo h2_hi h3_hi h4_lo hsq2
-- Term 2 lower bound matching leafSignedReal N i j P aR

private theorem rank_rect12_t2_low (c : RankCtx) (N i j P : ℕ) (hN : 1 ≤ N) (hij : i < j)
    (hjN : ((j + 1 : ℕ) : ℚ) / N ≤ 23 / 25) (hP : 0 < P)
    (hH : 4 * ((i + 1) ^ 3 + (j + 1) ^ 3) ≤ 4 * N ^ 3) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ R : ℕ, c.W₀ ≤ R →
      leafSignedReal N i j P (c.Gsum R / c.Hsum R) * c.Hsum R - C2 ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
            ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
              asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
  let xa : ℚ := (i : ℚ) / N
  let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
  let ya : ℚ := (j : ℚ) / N
  let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxa : 0 ≤ xa := by dsimp [xa]; positivity
  have hxab : xa < xb := by
    dsimp [xa, xb]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hNq
  have hxy : xb ≤ ya := by
    dsimp [xb, ya]; exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNq.le
  have hyab : ya < yb := by
    dsimp [ya, yb]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hNq
  have hyb_lt : yb < 1 := lt_of_le_of_lt hjN (by norm_num)
  have hxb : xb ≤ 1 := hxy.trans (hyab.le.trans hyb_lt.le)
  have hya : 0 ≤ ya := hxa.trans (hxab.le.trans hxy)
  obtain ⟨Cr, hCr, hr_s⟩ := rect_shift_all hxa hxab hxb hya hyab hyb_lt.le c.hW₀_ge1 c.hg_bd
  let p : ℝ := (P : ℝ) / 1000
  have hp : 0 < p := by dsimp [p]; positivity
  let dx : ℝ := (xb : ℝ) - xa
  let dy : ℝ := (yb : ℝ) - ya
  let Cx : ℝ := ((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * dx)
  let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
  have hdx_eq : dx = 1 / (N : ℝ) := by dsimp [dx, xa, xb]; push_cast; field_simp [hNr.ne']; ring
  have hdy_eq : dy = 1 / (N : ℝ) := by dsimp [dy, ya, yb]; push_cast; field_simp [hNr.ne']; ring
  let D : ℕ := 4 * N ^ 3
  let CxN : ℕ := (i + 1) ^ 4 - i ^ 4
  let CyN : ℕ := (j + 1) ^ 4 - j ^ 4
  have hCx_eq : Cx = (CxN : ℝ) / (D : ℝ) := by
    dsimp [Cx, CxN, D]; rw [hdx_eq]
    dsimp [xa, xb]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
    push_cast; field_simp [hNr.ne']
  have hCy_eq : Cy = (CyN : ℝ) / (D : ℝ) := by
    dsimp [Cy, CyN, D]; rw [hdy_eq]
    dsimp [ya, yb]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
    push_cast; field_simp [hNr.ne']
  -- Term 1 lower bound
  let U : ℕ := CxN + CyN
  let L : ℕ := 4 * (i ^ 3 + j ^ 3)
  let H : ℕ := 4 * ((i + 1) ^ 3 + (j + 1) ^ 3)
  let den : ℝ := (N : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (D : ℝ)
  have hD_pos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hU_eq : (U : ℝ) / D = Cx + Cy := by dsimp [U]; push_cast; rw [hCx_eq, hCy_eq]; ring
  have hterm2_nn (R : ℕ) : 0 ≤ ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
      ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) :=
    sum_nonneg fun w hw ↦ mul_nonneg (by positivity) (sum_nonneg fun v hv ↦ sum_nonneg fun u hu ↦ by
      have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
      have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
        rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
          dsimp [RankCtx.b]; push_cast; ring]
        exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
          (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
      exact (asymP_pos hnz).le)
  let qv := bestSlopeLow D U H P (candsLow D U H P)
  have hqv_eq : bestSlopeLow (4 * N ^ 3) ((i + 1) ^ 4 - i ^ 4 + ((j + 1) ^ 4 - j ^ 4))
      (4 * ((i + 1) ^ 3 + (j + 1) ^ 3)) P
      (candsLow (4 * N ^ 3) ((i + 1) ^ 4 - i ^ 4 + ((j + 1) ^ 4 - j ^ 4))
        (4 * ((i + 1) ^ 3 + (j + 1) ^ 3)) P) = qv := rfl
  by_cases hq0 : qv = 0
  · refine ⟨0, le_rfl, fun R _ ↦ ?_⟩
    unfold leafSignedReal; dsimp only
    rw [ite_eq_left hH, hqv_eq, hq0]
    simp only [↓reduceIte, zero_mul, sub_zero]
    exact hterm2_nn R
  · let q : ℝ := (qv : ℝ) / certQ
    have hq : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) (by norm_num [certQ])
    let cLoss : ℝ := (lossLow D H qv : ℝ) / ((certQ : ℝ) ^ 2 * D)
    have hcLoss_nn : 0 ≤ cLoss := by dsimp [cLoss]; positivity
    have hcLoss_eq : max 0 (2 * q ^ 2 * ((H : ℝ) / D) - q) = cLoss := by
      dsimp [cLoss, lossLow, q]
      split_ifs with hgt
      · have hle : qv * certQ * D ≤ 2 * qv * qv * H := hgt.le
        rw [max_eq_right]
        · push_cast [Nat.cast_sub hle]
          have hQr : (certQ : ℝ) ≠ 0 := by norm_num [certQ]
          field_simp [hQr, hD_pos.ne']
        · have hle_r : ((qv : ℝ) * certQ * D) ≤ 2 * qv * qv * H := by exact_mod_cast hle
          have hQr : (certQ : ℝ) > 0 := by norm_num [certQ]
          have heq : 2 * ((qv : ℝ) / certQ) ^ 2 * ((H : ℝ) / D) - (qv : ℝ) / certQ =
              (2 * qv * qv * H - qv * certQ * D) / ((certQ : ℝ) ^ 2 * D) := by
            field_simp [hQr.ne', hD_pos.ne']
          rw [heq]; exact div_nonneg (by linarith) (by positivity)
      · rw [max_eq_left, Nat.cast_zero, zero_div]
        have hle_r : 2 * (qv : ℝ) * qv * H ≤ qv * certQ * D := by exact_mod_cast (not_lt.mp hgt)
        have hQr : (certQ : ℝ) > 0 := by norm_num [certQ]
        have heq : 2 * ((qv : ℝ) / certQ) ^ 2 * ((H : ℝ) / D) - (qv : ℝ) / certQ =
            (2 * qv * qv * H - qv * certQ * D) / ((certQ : ℝ) ^ 2 * D) := by
          field_simp [hQr.ne', hD_pos.ne']
        rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    refine ⟨(q + 4 * q ^ 2 + 2 * cLoss) * Cr + 2 * (q + 2 * q ^ 2) * c.K₁, by positivity, ?_⟩
    intro R hR
    have hH_pos : 0 < c.Hsum R :=
      c.hH_pos hR
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hr_s R hR
    have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :
        (q - cLoss) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ)) -
        (q ^ 2 - cLoss) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
        q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
          ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) +
        q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
          ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
        (q + 2 * q ^ 2) * (c.K₁ : ℝ) * (1 / (w : ℝ) ^ 2) ≤
        (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
          asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
      have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwK : c.K₁ ≤ w := c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hpt (v : ℕ) (hv : v ∈ slice ya yb w) (u : ℕ) (hu : u ∈ slice xa xb w) :
          q + q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
            (1 - c.g w / (w : ℝ) ^ 3) * cLoss -
            (if u < c.K₁ then q + 2 * q ^ 2 else 0) ≤
          asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
        have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
        have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
        have hv_lt : v < w := by
          have h1 : (v : ℝ) ≤ (yb : ℝ) * w := (mem_filter.mp hv).2.2
          have h2 : (yb : ℝ) < 1 := by exact_mod_cast hyb_lt
          exact_mod_cast (show (v : ℝ) < w by nlinarith)
        have hu_lt : u < v := by
          have h1 : (u : ℝ) ≤ (xb : ℝ) * w := (mem_filter.mp hu).2.2
          have h2 : (ya : ℝ) * w < v := (mem_filter.mp hv).2.1
          have h3 : (xb : ℝ) * w ≤ (ya : ℝ) * w :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hwp.le
          exact_mod_cast (h1.trans_lt (h3.trans_lt h2))
        by_cases huK : c.K₁ ≤ u
        · rw [ite_eq_right (not_lt.mpr huK), sub_zero]
          rw [show c.g w = c.b w from ite_eq_left hwK,
              show c.g v = c.b v from ite_eq_left (huK.trans hu_lt.le),
              show c.g u = c.b u from ite_eq_left huK]
          have hZ0 : 0 < c.b w / (w : ℝ) ^ 3 := div_pos (c.hb_pos hw1) (pow_pos hwp 3)
          have hZ1 : c.b w / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (c.hb_le_cube hwK)
          have hXs : c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 ≤
              ((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (add_le_add (c.hb_le_cube huK)
              (c.hb_le_cube (huK.trans hu_lt.le))) (by positivity)
          have hsH : ((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 ≤ (H : ℝ) / D := by
            have hu_ub : (u : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / N * w := by
              have := (mem_filter.mp hu).2.2; dsimp [xb] at this; push_cast at this ⊢; exact this
            have hv_ub : (v : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / N * w := by
              have := (mem_filter.mp hv).2.2; dsimp [yb] at this; push_cast at this ⊢; exact this
            have hu3 : (u : ℝ) ^ 3 ≤ (((i + 1 : ℕ) : ℝ) / N * w) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hu_ub 3
            have hv3 : (v : ℝ) ^ 3 ≤ (((j + 1 : ℕ) : ℝ) / N * w) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hv_ub 3
            have hsum_eq : ((((i + 1 : ℕ) : ℝ) / N * w) ^ 3 + (((j + 1 : ℕ) : ℝ) / N * w) ^ 3) /
                (w : ℝ) ^ 3 = (H : ℝ) / D := by
              dsimp [H, D]; push_cast; field_simp [hwp.ne', hNr.ne']
            exact (div_le_div_of_nonneg_right (add_le_add hu3 hv3) (by positivity)).trans_eq hsum_eq
          have hH1 : (H : ℝ) / D ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast hH)
          have hnz : c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 - c.b w / (w : ℝ) ^ 3 ≠ 0 := by
            rw [show c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 - c.b w / (w : ℝ) ^ 3 =
                (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 by ring,
              show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
                dsimp [RankCtx.b]; push_cast; ring]
            exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
              (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
          have hmin := asymP_minorant_low (div_nonneg (c.hb_nonneg u) (by positivity))
            (div_nonneg (c.hb_nonneg v) (by positivity)) hZ0 hZ1 hXs hsH hH1 hq hnz
          rw [hcLoss_eq] at hmin
          have heq_arg : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 =
              c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 - c.b w / (w : ℝ) ^ 3 := by ring
          rw [heq_arg]; exact hmin
        · rw [ite_eq_left (Nat.lt_of_not_ge huK)]
          have hgu1 : c.g u / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr
            ((c.hg_bd u hu1).2.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hu_lt.trans hv_lt).le) 3))
          have hgv1 : c.g v / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr
            ((c.hg_bd v hv1).2.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hv_lt.le) 3))
          have hgw0 : 0 ≤ c.g w / (w : ℝ) ^ 3 := div_nonneg (c.hg_bd w hw1).1 (by positivity)
          have hgw1 : c.g w / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (c.hg_bd w hw1).2
          have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
            rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
              dsimp [RankCtx.b]; push_cast; ring]
            exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
              (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
          have hpos_r := (asymP_pos hnz).le
          have hloss_nn : 0 ≤ (1 - c.g w / (w : ℝ) ^ 3) * cLoss := mul_nonneg (by linarith) hcLoss_nn
          nlinarith [sq_nonneg q]
      have hsum_pt : (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
            (q + q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
              (1 - c.g w / (w : ℝ) ^ 3) * cLoss)) -
          (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
            (if u < c.K₁ then q + 2 * q ^ 2 else 0)) ≤
          ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
            asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun v hv ↦ ?_
        rw [← sum_sub_distrib]
        exact sum_le_sum fun u hu ↦ hpt v hv u hu
      have hdrop : ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
          (if u < c.K₁ then q + 2 * q ^ 2 else 0) ≤ (q + 2 * q ^ 2) * (c.K₁ : ℝ) * w := by
        calc _ ≤ ∑ _v ∈ slice ya yb w, ∑ _u ∈ range c.K₁, (q + 2 * q ^ 2) := by
              refine sum_le_sum fun v _ ↦ ?_
              rw [← sum_filter]
              exact sum_le_sum_of_subset_of_nonneg
                (fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2) fun _ _ _ ↦ by positivity
          _ = ((slice ya yb w).card : ℝ) * ((c.K₁ : ℝ) * (q + 2 * q ^ 2)) := by simp only [sum_const, nsmul_eq_mul, card_range]
          _ ≤ (w : ℝ) * ((c.K₁ : ℝ) * (q + 2 * q ^ 2)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast slice_card_le_w) (by positivity)
          _ = (q + 2 * q ^ 2) * (c.K₁ : ℝ) * w := by ring
      have hmul := mul_le_mul_of_nonneg_left (show
        (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
          (q + q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
            (1 - c.g w / (w : ℝ) ^ 3) * cLoss)) - (q + 2 * q ^ 2) * (c.K₁ : ℝ) * w ≤
        ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
          asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) by linarith)
        (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 3)
      have hrew : (1 / (w : ℝ) ^ 3) * (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
          (q + q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
            (1 - c.g w / (w : ℝ) ^ 3) * cLoss)) =
          (q - cLoss) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ)) -
          (q ^ 2 - cLoss) * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
            ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
          q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
            ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) +
          q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
            ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) := by
        have hin (v : ℕ) : ∑ u ∈ slice xa xb w,
            (q + q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
              (1 - c.g w / (w : ℝ) ^ 3) * cLoss) =
            ((slice xa xb w).card : ℝ) *
              ((q - cLoss) - (q ^ 2 - cLoss) * (c.g w / (w : ℝ) ^ 3) + q ^ 2 * (c.g v / (w : ℝ) ^ 3)) +
            q ^ 2 * ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3 := by
          rw [mul_sum]
          have : ∑ u ∈ slice xa xb w,
              (((q - cLoss) - (q ^ 2 - cLoss) * (c.g w / (w : ℝ) ^ 3) + q ^ 2 * (c.g v / (w : ℝ) ^ 3)) +
                q ^ 2 * (c.g u / (w : ℝ) ^ 3)) =
              ∑ u ∈ slice xa xb w,
              (q + q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
                (1 - c.g w / (w : ℝ) ^ 3) * cLoss) :=
            sum_congr rfl fun u _ ↦ by ring
          rw [← this, sum_add_distrib, sum_const, nsmul_eq_mul]
        simp_rw [hin, sum_add_distrib, sum_const, nsmul_eq_mul]
        have hsv : ∑ v ∈ slice ya yb w,
            ((slice xa xb w).card : ℝ) *
              ((q - cLoss) - (q ^ 2 - cLoss) * (c.g w / (w : ℝ) ^ 3) + q ^ 2 * (c.g v / (w : ℝ) ^ 3)) =
            ((slice ya yb w).card : ℝ) * ((slice xa xb w).card : ℝ) *
              ((q - cLoss) - (q ^ 2 - cLoss) * (c.g w / (w : ℝ) ^ 3)) +
            ((slice xa xb w).card : ℝ) * q ^ 2 * ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3 := by
          have : ∑ v ∈ slice ya yb w,
              (((slice xa xb w).card : ℝ) * ((q - cLoss) - (q ^ 2 - cLoss) * (c.g w / (w : ℝ) ^ 3)) +
                ((slice xa xb w).card : ℝ) * q ^ 2 * (c.g v / (w : ℝ) ^ 3)) =
              ∑ v ∈ slice ya yb w,
              ((slice xa xb w).card : ℝ) *
                ((q - cLoss) - (q ^ 2 - cLoss) * (c.g w / (w : ℝ) ^ 3) + q ^ 2 * (c.g v / (w : ℝ) ^ 3)) :=
            sum_congr rfl fun v _ ↦ by ring
          rw [← this, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
        rw [hsv]; ring
      have hker : (1 / (w : ℝ) ^ 3) * ((q + 2 * q ^ 2) * (c.K₁ : ℝ) * w) =
          (q + 2 * q ^ 2) * (c.K₁ : ℝ) * (1 / (w : ℝ) ^ 2) := by field_simp [hwp.ne']
      linarith
    have htot := sum_le_sum hw_lb
    simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at htot
    have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
    have hA_err : |(q - cLoss) * ((∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ((slice ya yb w).card : ℝ)) - dx * dy * c.Hsum R)| ≤ (q + cLoss) * Cr := by
      rw [abs_mul]
      refine mul_le_mul ?_ hs1 (abs_nonneg _) (by positivity)
      calc |q - cLoss| ≤ |q| + |cLoss| := abs_sub q cLoss
        _ = q + cLoss := by rw [abs_of_pos hq, abs_of_nonneg hcLoss_nn]
    have hB_err : |(q ^ 2 - cLoss) * ((∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
        ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) - dx * dy * c.Gsum R)| ≤ (q ^ 2 + cLoss) * Cr := by
      rw [abs_mul]
      refine mul_le_mul ?_ hs2 (abs_nonneg _) (by positivity)
      calc |q ^ 2 - cLoss| ≤ |q ^ 2| + |cLoss| := abs_sub (q ^ 2) cLoss
        _ = q ^ 2 + cLoss := by rw [abs_of_nonneg (sq_nonneg q), abs_of_nonneg hcLoss_nn]
    have hC_lo := (abs_le.mp hs3).1
    have hD_lo := (abs_le.mp hs4).1
    have hleaf_eq : leafSignedReal N i j P (c.Gsum R / c.Hsum R) * c.Hsum R =
        (q - cLoss) * (dx * dy * c.Hsum R) - (q ^ 2 - cLoss) * (dx * dy * c.Gsum R) +
        q ^ 2 * (dx * dy * Cx * c.Gsum R) + q ^ 2 * (dx * dy * Cy * c.Gsum R) := by
      unfold leafSignedReal; dsimp only
      rw [ite_eq_left hH, hqv_eq, ite_eq_right hq0]

      dsimp [q, cLoss]
      rw [hdx_eq, hdy_eq, hCx_eq, hCy_eq]
      dsimp [D, U, CxN, CyN, H]; push_cast
      have hQr : (certQ : ℝ) ≠ 0 := by norm_num [certQ]
      field_simp [hNr.ne', hQr, hH_pos.ne']
      ring
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at htot
    exact combine_t2_low hq hcLoss_nn hCr (Nat.cast_nonneg c.K₁) htot hleaf_eq hA_err hB_err hC_lo hD_lo hsq2

private lemma rank_rect12_t2_high_w (c : RankCtx) {N i j w : ℕ} {q alpha : ℝ}
    (hN : 1 ≤ N) (hij : i < j) (hjN : ((j + 1 : ℕ) : ℚ) / N ≤ 23 / 25)
    (hL : 4 * (i ^ 3 + j ^ 3) > 4 * N ^ 3)
    (hw1 : 1 ≤ w) (hwK : c.K₁ ≤ w) (hq : 0 < q) (halpha_nn : 0 ≤ alpha)
    (halpha_eq : alpha =
      max (q * ((4 * (i ^ 3 + j ^ 3) : ℕ) : ℝ) /
          (((4 * (i ^ 3 + j ^ 3) : ℕ) : ℝ) - ((4 * N ^ 3 : ℕ) : ℝ)))
        (q + 2 * q ^ 2) /
      (((4 * (i ^ 3 + j ^ 3) : ℕ) : ℝ) / ((4 * N ^ 3 : ℕ) : ℝ))) :
    let xa : ℚ := (i : ℚ) / N
    let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
    let ya : ℚ := (j : ℚ) / N
    let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
    2 * q * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ)) +
    q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
      ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) -
    q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
      ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) -
    q ^ 2 * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
      ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
    alpha * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
      ∑ u ∈ slice xa xb w, (u : ℝ) ^ 3 / (w : ℝ) ^ 3) -
    alpha * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
      ∑ v ∈ slice ya yb w, (v : ℝ) ^ 3 / (w : ℝ) ^ 3) +
    alpha * ((1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) *
      ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) +
    alpha * ((1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) *
      ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
    (2 * q + q ^ 2) * (c.K₁ : ℝ) * (1 / (w : ℝ) ^ 2) ≤
    (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
      asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
  dsimp only
  let xa : ℚ := (i : ℚ) / N
  let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
  let ya : ℚ := (j : ℚ) / N
  let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
  let D : ℕ := 4 * N ^ 3
  let L : ℕ := 4 * (i ^ 3 + j ^ 3)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hxy : xb ≤ ya := div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)
  have hyb_lt : yb < 1 := lt_of_le_of_lt hjN (by norm_num)
  have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hpt (v : ℕ) (hv : v ∈ slice ya yb w) (u : ℕ) (hu : u ∈ slice xa xb w) :
      2 * q - q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
        alpha * (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
          c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3) -
        (if u < c.K₁ then 2 * q + q ^ 2 else 0) ≤
      asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
    have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hv_lt : v < w := by
      have h1 : (v : ℝ) ≤ (yb : ℝ) * w := (mem_filter.mp hv).2.2
      have h2 : (yb : ℝ) < 1 := by exact_mod_cast hyb_lt
      exact_mod_cast (show (v : ℝ) < w by nlinarith)
    have hu_lt : u < v := by
      have h1 : (u : ℝ) ≤ (xb : ℝ) * w := (mem_filter.mp hu).2.2
      have h2 : (ya : ℝ) * w < v := (mem_filter.mp hv).2.1
      have h3 : (xb : ℝ) * w ≤ (ya : ℝ) * w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hwp.le
      exact_mod_cast (h1.trans_lt (h3.trans_lt h2))
    by_cases huK : c.K₁ ≤ u
    · rw [ite_eq_right (not_lt.mpr huK), sub_zero]
      rw [show c.g w = c.b w from ite_eq_left hwK,
          show c.g v = c.b v from ite_eq_left (huK.trans hu_lt.le),
          show c.g u = c.b u from ite_eq_left huK]
      have hZ0 : 0 < c.b w / (w : ℝ) ^ 3 := div_pos (c.hb_pos hw1) (pow_pos hwp 3)
      have hZ1 : c.b w / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (c.hb_le_cube hwK)
      have hXs : c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 ≤
          ((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (add_le_add (c.hb_le_cube huK)
          (c.hb_le_cube (huK.trans hu_lt.le))) (by positivity)
      have hLs : (L : ℝ) / D ≤ ((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 := by
        have hu_lb : (i : ℝ) / N * w ≤ u := by
          have := (mem_filter.mp hu).2.1; dsimp [xa] at this; push_cast at this ⊢; linarith
        have hv_lb : (j : ℝ) / N * w ≤ v := by
          have := (mem_filter.mp hv).2.1; dsimp [ya] at this; push_cast at this ⊢; linarith
        have hu3 : ((i : ℝ) / N * w) ^ 3 ≤ (u : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hu_lb 3
        have hv3 : ((j : ℝ) / N * w) ^ 3 ≤ (v : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hv_lb 3
        have hsum_eq : (L : ℝ) / D =
            (((i : ℝ) / N * w) ^ 3 + ((j : ℝ) / N * w) ^ 3) / (w : ℝ) ^ 3 := by
          dsimp [L, D]; push_cast; field_simp [hwp.ne', hNr.ne']
        rw [hsum_eq]; exact div_le_div_of_nonneg_right (add_le_add hu3 hv3) (by positivity)
      have hL1 : 1 < (L : ℝ) / D := (one_lt_div hD_pos).mpr (by exact_mod_cast hL)
      have hnz : c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 - c.b w / (w : ℝ) ^ 3 ≠ 0 := by
        rw [show c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 - c.b w / (w : ℝ) ^ 3 =
            (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 by ring,
          show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
            dsimp [RankCtx.b]; push_cast; ring]
        exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
          (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
      have hmin := asymP_minorant_high (div_nonneg (c.hb_nonneg u) (by positivity))
        (div_nonneg (c.hb_nonneg v) (by positivity)) hZ0 hZ1 hXs hLs hL1 hq hnz
      have hmq_arg : q * ((L : ℝ) / D) / ((L : ℝ) / D - 1) = q * (L : ℝ) / ((L : ℝ) - D) := by
        have hLDr : (L : ℝ) - D ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hL)).ne'
        have hLDr2 : (L : ℝ) / D - 1 ≠ 0 := by
          intro h0; apply hLDr
          have := congrArg (· * (D : ℝ)) h0
          field_simp [hD_pos.ne'] at this; linarith
        field_simp [hD_pos.ne', hLDr, hLDr2]
      have hrew_m : (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
          c.b u / (w : ℝ) ^ 3 - c.b v / (w : ℝ) ^ 3) / ((L : ℝ) / D) *
          max (q * ((L : ℝ) / D) / ((L : ℝ) / D - 1)) (q + 2 * q ^ 2) =
          alpha * (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
            c.b u / (w : ℝ) ^ 3 - c.b v / (w : ℝ) ^ 3) := by
        rw [hmq_arg]; dsimp only [L, D]; rw [halpha_eq]; ring
      have hrew_a : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 =
          c.b u / (w : ℝ) ^ 3 + c.b v / (w : ℝ) ^ 3 - c.b w / (w : ℝ) ^ 3 := by ring
      rw [hrew_m] at hmin; rw [hrew_a]; linarith [hmin]
    · rw [ite_eq_left (Nat.lt_of_not_ge huK)]
      have hgu0 : 0 ≤ c.g u / (w : ℝ) ^ 3 := div_nonneg (c.hg_bd u hu1).1 (by positivity)
      have hgv0 : 0 ≤ c.g v / (w : ℝ) ^ 3 := div_nonneg (c.hg_bd v hv1).1 (by positivity)
      have hgw1 : c.g w / (w : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (c.hg_bd w hw1).2
      have hgap_nn : 0 ≤ ((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
          c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3 := by
        have h1 := (c.hg_bd u hu1).2; have h2 := (c.hg_bd v hv1).2
        rw [← sub_div, ← sub_div]
        exact div_nonneg (by linarith) (by positivity)
      have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
        rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
          dsimp [RankCtx.b]; push_cast; ring]
        exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
          (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
      have hpos_r := (asymP_pos hnz).le
      have hq_term : 0 ≤ q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3 + 1) :=
        mul_nonneg (sq_nonneg q) (by linarith)
      have ha_term : 0 ≤ alpha * (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
          c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3) :=
        mul_nonneg halpha_nn hgap_nn
      linarith
  have hsum_pt : (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        (2 * q - q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
          alpha * (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
            c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3))) -
      (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        (if u < c.K₁ then 2 * q + q ^ 2 else 0)) ≤
      ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun v hv ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_le_sum fun u hu ↦ hpt v hv u hu
  have hdrop : ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
      (if u < c.K₁ then 2 * q + q ^ 2 else 0) ≤ (2 * q + q ^ 2) * (c.K₁ : ℝ) * w := by
    calc _ ≤ ∑ _v ∈ slice ya yb w, ∑ _u ∈ range c.K₁, (2 * q + q ^ 2) := by
          refine sum_le_sum fun v _ ↦ ?_
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2) fun _ _ _ ↦ by positivity
      _ = ((slice ya yb w).card : ℝ) * ((c.K₁ : ℝ) * (2 * q + q ^ 2)) := by simp only [sum_const, nsmul_eq_mul, card_range]
      _ ≤ (w : ℝ) * ((c.K₁ : ℝ) * (2 * q + q ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast slice_card_le_w) (by positivity)
      _ = (2 * q + q ^ 2) * (c.K₁ : ℝ) * w := by ring
  have hmul := mul_le_mul_of_nonneg_left (show
    (∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
      (2 * q - q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
        alpha * (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
          c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3))) - (2 * q + q ^ 2) * (c.K₁ : ℝ) * w ≤
    ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
      asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) by linarith)
    (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 3)
  have hrew := t2_high_inner_rw (slice xa xb w) (slice ya yb w) (1 / (w : ℝ) ^ 3)
    (c.g w / (w : ℝ) ^ 3) q alpha (fun k ↦ c.g k / (w : ℝ) ^ 3)
    (fun u ↦ (u : ℝ) ^ 3 / (w : ℝ) ^ 3) (fun v ↦ (v : ℝ) ^ 3 / (w : ℝ) ^ 3)
  have hlhs_eq : (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
      (2 * q - q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
        alpha * (((u : ℝ) ^ 3 + (v : ℝ) ^ 3) / (w : ℝ) ^ 3 -
          c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3)) =
      (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
      (2 * q - q ^ 2 * (c.g u / (w : ℝ) ^ 3 + c.g v / (w : ℝ) ^ 3 - c.g w / (w : ℝ) ^ 3) -
        alpha * ((u : ℝ) ^ 3 / (w : ℝ) ^ 3 + (v : ℝ) ^ 3 / (w : ℝ) ^ 3 -
          c.g u / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3)) :=
    congrArg _ (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [add_div])
  rw [mul_sub, hlhs_eq] at hmul
  have hker : (1 / (w : ℝ) ^ 3) * ((2 * q + q ^ 2) * (c.K₁ : ℝ) * w) =
      (2 * q + q ^ 2) * (c.K₁ : ℝ) * (1 / (w : ℝ) ^ 2) := by field_simp [hwp.ne']
  rw [hrew, hker] at hmul
  exact hmul

private theorem rank_rect12_t2_high (c : RankCtx) (N i j P : ℕ) (hN : 1 ≤ N) (hij : i < j)
    (hjN : ((j + 1 : ℕ) : ℚ) / N ≤ 23 / 25) (hP : 0 < P)
    (hH : ¬ (4 * ((i + 1) ^ 3 + (j + 1) ^ 3) ≤ 4 * N ^ 3))
    (hL : 4 * (i ^ 3 + j ^ 3) > 4 * N ^ 3) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ R : ℕ, c.W₀ ≤ R →
      leafSignedReal N i j P (c.Gsum R / c.Hsum R) * c.Hsum R - C2 ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
            ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
              asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
  let xa : ℚ := (i : ℚ) / N
  let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
  let ya : ℚ := (j : ℚ) / N
  let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxa : 0 ≤ xa := by dsimp [xa]; positivity
  have hxab : xa < xb := by
    dsimp [xa, xb]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hNq
  have hxy : xb ≤ ya := by
    dsimp [xb, ya]; exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNq.le
  have hyab : ya < yb := by
    dsimp [ya, yb]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hNq
  have hyb_lt : yb < 1 := lt_of_le_of_lt hjN (by norm_num)
  have hxb : xb ≤ 1 := hxy.trans (hyab.le.trans hyb_lt.le)
  have hya : 0 ≤ ya := hxa.trans (hxab.le.trans hxy)
  obtain ⟨Cr, hCr, hr_s⟩ := rect_shift_all hxa hxab hxb hya hyab hyb_lt.le c.hW₀_ge1 c.hg_bd
  obtain ⟨Ci, hCi, hi_s⟩ := rect_shift_all hxa hxab hxb hya hyab hyb_lt.le c.hW₀_ge1
    (g := fun u ↦ (u : ℝ) ^ 3) (fun u _ ↦ ⟨by positivity, le_rfl⟩)
  let p : ℝ := (P : ℝ) / 1000
  have hp : 0 < p := by dsimp [p]; positivity
  let dx : ℝ := (xb : ℝ) - xa
  let dy : ℝ := (yb : ℝ) - ya
  let Cx : ℝ := ((xb : ℝ) ^ 4 - (xa : ℝ) ^ 4) / (4 * dx)
  let Cy : ℝ := ((yb : ℝ) ^ 4 - (ya : ℝ) ^ 4) / (4 * dy)
  have hdx_eq : dx = 1 / (N : ℝ) := by dsimp [dx, xa, xb]; push_cast; field_simp [hNr.ne']; ring
  have hdy_eq : dy = 1 / (N : ℝ) := by dsimp [dy, ya, yb]; push_cast; field_simp [hNr.ne']; ring
  let D : ℕ := 4 * N ^ 3
  let CxN : ℕ := (i + 1) ^ 4 - i ^ 4
  let CyN : ℕ := (j + 1) ^ 4 - j ^ 4
  have hCx_eq : Cx = (CxN : ℝ) / (D : ℝ) := by
    dsimp [Cx, CxN, D]; rw [hdx_eq]
    dsimp [xa, xb]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
    push_cast; field_simp [hNr.ne']
  have hCy_eq : Cy = (CyN : ℝ) / (D : ℝ) := by
    dsimp [Cy, CyN, D]; rw [hdy_eq]
    dsimp [ya, yb]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
    push_cast; field_simp [hNr.ne']

  -- Term 1 lower bound
  let U : ℕ := CxN + CyN
  let L : ℕ := 4 * (i ^ 3 + j ^ 3)
  let H : ℕ := 4 * ((i + 1) ^ 3 + (j + 1) ^ 3)
  let den : ℝ := (N : ℝ) ^ 2 * 1000 * (certQ : ℝ) ^ 2 * (D : ℝ)
  have hD_pos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hU_eq : (U : ℝ) / D = Cx + Cy := by dsimp [U]; push_cast; rw [hCx_eq, hCy_eq]; ring
  have hterm2_nn (R : ℕ) : 0 ≤ ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
      ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
        asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) :=
    sum_nonneg fun w hw ↦ mul_nonneg (by positivity) (sum_nonneg fun v hv ↦ sum_nonneg fun u hu ↦ by
      have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
      have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
        rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
          dsimp [RankCtx.b]; push_cast; ring]
        exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
          (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
      exact (asymP_pos hnz).le)
  let qv := bestSlopeHigh D U L P (candsHigh D U L P)
  have hqv_eq : bestSlopeHigh (4 * N ^ 3) ((i + 1) ^ 4 - i ^ 4 + ((j + 1) ^ 4 - j ^ 4))
      (4 * (i ^ 3 + j ^ 3)) P
      (candsHigh (4 * N ^ 3) ((i + 1) ^ 4 - i ^ 4 + ((j + 1) ^ 4 - j ^ 4))
        (4 * (i ^ 3 + j ^ 3)) P) = qv := rfl
  by_cases hq0 : qv = 0
  · refine ⟨0, le_rfl, fun R _ ↦ ?_⟩
    unfold leafSignedReal; dsimp only
    rw [ite_eq_right hH, ite_eq_left hL, hqv_eq, hq0]
    simp only [↓reduceIte, zero_mul, sub_zero]
    exact hterm2_nn R
  · let q : ℝ := (qv : ℝ) / certQ
    have hq : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) (by norm_num [certQ])
    let Mq : ℝ := max (q * (L : ℝ) / ((L : ℝ) - D)) (q + 2 * q ^ 2)
    have hMq_nn : 0 ≤ Mq := (le_max_right _ _).trans' (by positivity)
    let cLoss : ℝ := (lossHigh D U L qv : ℝ) / ((certQ : ℝ) ^ 2 * D)
    have hloss_bd : (U : ℝ) / L * Mq ≤ cLoss := by
      dsimp [cLoss, Mq, lossHigh, q]
      have hQr : (0 : ℝ) < certQ := by norm_num [certQ]
      have hLD : 0 < L - D := by omega
      have hLDr : (0 : ℝ) < (L : ℝ) - D := sub_pos.mpr (Nat.cast_lt.mpr hL)
      have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      rw [mul_max_of_nonneg _ _ (by positivity)]
      apply max_le
      · have h1 := nat_ceil_div_ge (qv * certQ * D * U) (L - D) hLD
        have hge : (((qv * certQ * D * U + (L - D) - 1) / (L - D) : ℕ) : ℝ) ≤
            ((if (qv * certQ * D * U + (L - D) - 1) / (L - D) ≥
                 (U * (qv * certQ + 2 * qv * qv) * D + L - 1) / L
              then (qv * certQ * D * U + (L - D) - 1) / (L - D)
              else (U * (qv * certQ + 2 * qv * qv) * D + L - 1) / L : ℕ) : ℝ) := by
          split_ifs with hge
          · exact le_rfl
          · exact_mod_cast (show _ ≤ _ by omega)
        have heq : (U : ℝ) / L * ((qv : ℝ) / certQ * L / ((L : ℝ) - D)) =
            (((qv * certQ * D * U : ℕ) : ℝ) / ((L - D : ℕ) : ℝ)) / ((certQ : ℝ) ^ 2 * D) := by
          rw [Nat.cast_sub hL.le]; push_cast
          field_simp [hQr.ne', hD_pos.ne', hLr.ne', hLDr.ne']
          have hsub_ne : (L : ℝ) - D ≠ 0 := hLDr.ne'
          dsimp [L, D] at hsub_ne ⊢; push_cast at hsub_ne ⊢
          have hsub2 : (i : ℝ) ^ 3 + (j : ℝ) ^ 3 - (N : ℝ) ^ 3 ≠ 0 := by intro h0; apply hsub_ne; linarith
          field_simp [hsub2]
        rw [heq]; exact div_le_div_of_nonneg_right (h1.trans hge) (by positivity)
      · have h1 := nat_ceil_div_ge (U * (qv * certQ + 2 * qv * qv) * D) L (by omega)
        have hge : (((U * (qv * certQ + 2 * qv * qv) * D + L - 1) / L : ℕ) : ℝ) ≤
            ((if (qv * certQ * D * U + (L - D) - 1) / (L - D) ≥
                 (U * (qv * certQ + 2 * qv * qv) * D + L - 1) / L
              then (qv * certQ * D * U + (L - D) - 1) / (L - D)
              else (U * (qv * certQ + 2 * qv * qv) * D + L - 1) / L : ℕ) : ℝ) := by
          split_ifs with hge
          · exact_mod_cast hge
          · exact le_rfl
        have heq : (U : ℝ) / L * ((qv : ℝ) / certQ + 2 * ((qv : ℝ) / certQ) ^ 2) =
            (((U * (qv * certQ + 2 * qv * qv) * D : ℕ) : ℝ) / (L : ℝ)) / ((certQ : ℝ) ^ 2 * D) := by
          push_cast; field_simp [hQr.ne', hD_pos.ne', hLr.ne']
        rw [heq]; exact div_le_div_of_nonneg_right (h1.trans hge) (by positivity)
    let alpha : ℝ := Mq / ((L : ℝ) / D)
    have halpha_nn : 0 ≤ alpha := div_nonneg hMq_nn (by positivity)
    refine ⟨(2 * q + 3 * q ^ 2) * Cr + alpha * (2 * Ci + 2 * Cr) +
        2 * (2 * q + q ^ 2) * c.K₁, by positivity, ?_⟩
    intro R hR
    have hH_pos : 0 < c.Hsum R :=
      c.hH_pos hR
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hr_s R hR
    obtain ⟨_, _, hi3, hi4⟩ := hi_s R hR
    have hGid : ∑ w ∈ Icc c.W₀ R, (w : ℝ) ^ 3 / (w : ℝ) ^ 4 = c.Hsum R := by
      dsimp [RankCtx.Hsum]; refine sum_congr rfl fun w hw ↦ ?_
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by have := (mem_Icc.mp hw).1; have := c.hW₀_ge1; omega)
      field_simp [hwp.ne']
    rw [hGid] at hi3 hi4
    have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :=
      rank_rect12_t2_high_w c hN hij hjN hL
        (c.hW₀_ge1.trans (mem_Icc.mp hw).1) (c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1)
        hq halpha_nn rfl
    have htot : 2 * q * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ)) +
        q ^ 2 * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ((slice ya yb w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) -
        q ^ 2 * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) * ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) -
        q ^ 2 * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
        alpha * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) * ∑ u ∈ slice xa xb w, (u : ℝ) ^ 3 / (w : ℝ) ^ 3) -
        alpha * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ∑ v ∈ slice ya yb w, (v : ℝ) ^ 3 / (w : ℝ) ^ 3) +
        alpha * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice ya yb w).card : ℝ) * ∑ u ∈ slice xa xb w, c.g u / (w : ℝ) ^ 3) +
        alpha * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ((slice xa xb w).card : ℝ) * ∑ v ∈ slice ya yb w, c.g v / (w : ℝ) ^ 3) -
        (2 * q + q ^ 2) * (c.K₁ : ℝ) * (∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2) ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
          asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
      refine le_trans (le_of_eq ?_) (sum_le_sum hw_lb)
      rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
        ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
    have h1_lo := (abs_le.mp hs1).1
    have h2_lo := (abs_le.mp hs2).1
    have h3_hi := (abs_le.mp hs3).2
    have h4_hi := (abs_le.mp hs4).2
    have h3_lo := (abs_le.mp hs3).1
    have h4_lo := (abs_le.mp hs4).1
    have hi3_hi := (abs_le.mp hi3).2
    have hi4_hi := (abs_le.mp hi4).2
    have hHG_nn : 0 ≤ c.Hsum R - c.Gsum R := c.hHG_nn
    have halpha_U : alpha * (Cx + Cy) = (U : ℝ) / L * Mq := by
      dsimp [alpha]; rw [← hU_eq]; field_simp [hD_pos.ne', (Nat.cast_pos.mpr (show 0 < L by omega)).ne']
    have hloss_step : dx * dy * ((U : ℝ) / L * Mq) * (c.Hsum R - c.Gsum R) ≤
        dx * dy * cLoss * (c.Hsum R - c.Gsum R) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hloss_bd (by rw [hdx_eq, hdy_eq]; positivity)) hHG_nn
    have hleaf_eq : leafSignedReal N i j P (c.Gsum R / c.Hsum R) * c.Hsum R =
        2 * q * (dx * dy * c.Hsum R) + q ^ 2 * (dx * dy * c.Gsum R) -
        q ^ 2 * (dx * dy * Cx * c.Gsum R) - q ^ 2 * (dx * dy * Cy * c.Gsum R) -
        dx * dy * cLoss * (c.Hsum R - c.Gsum R) := by
      unfold leafSignedReal; dsimp only
      rw [ite_eq_right hH, ite_eq_left hL, hqv_eq, ite_eq_right hq0]

      dsimp [q, cLoss]
      rw [hdx_eq, hdy_eq, hCx_eq, hCy_eq]
      dsimp [D, U, CxN, CyN, L]; push_cast
      have hQr : (certQ : ℝ) ≠ 0 := by norm_num [certQ]
      field_simp [hNr.ne', hQr, hD_pos.ne', hH_pos.ne']
      ring
    have halpha_comb : alpha * (dx * dy * Cx * c.Hsum R) + alpha * (dx * dy * Cy * c.Hsum R) -
        alpha * (dx * dy * Cx * c.Gsum R) - alpha * (dx * dy * Cy * c.Gsum R) =
        dx * dy * ((U : ℝ) / L * Mq) * (c.Hsum R - c.Gsum R) := by
      linear_combination dx * dy * (c.Hsum R - c.Gsum R) * halpha_U
    exact combine_t2_high hq halpha_nn (Nat.cast_nonneg c.K₁) htot hleaf_eq halpha_comb hloss_step
      h1_lo h2_lo h3_hi h4_hi hi3_hi hi4_hi h3_lo h4_lo hsq2

private theorem rank_rect12 (c : RankCtx) (N i j P : ℕ) (hN : 1 ≤ N) (hij : i < j)
    (hjN : ((j + 1 : ℕ) : ℚ) / N ≤ 23 / 25) (hP : 0 < P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let p : ℝ := (P : ℝ) / 1000
      let aR : ℝ := c.Gsum R / c.Hsum R
      let xa : ℚ := (i : ℚ) / N
      let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
      let ya : ℚ := (j : ℚ) / N
      let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
      (leafInvReal N i j * (2 * p - aR) / p ^ 2 + leafSignedReal N i j P aR) * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
            (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
  obtain ⟨C1, hC1, h1⟩ := rank_rect12_t1 c N i j P hN hij hjN hP
  have hterm2 : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ R : ℕ, c.W₀ ≤ R →
      leafSignedReal N i j P (c.Gsum R / c.Hsum R) * c.Hsum R - C2 ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
            ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
              asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
    by_cases hH : 4 * ((i + 1) ^ 3 + (j + 1) ^ 3) ≤ 4 * N ^ 3
    · exact rank_rect12_t2_low c N i j P hN hij hjN hP hH
    · by_cases hL : 4 * (i ^ 3 + j ^ 3) > 4 * N ^ 3
      · exact rank_rect12_t2_high c N i j P hN hij hjN hP hH hL
      · refine ⟨0, le_rfl, fun R _ ↦ ?_⟩
        unfold leafSignedReal; dsimp only
        simp only [ite_eq_right hH, ite_eq_right hL, zero_mul, sub_zero]
        exact sum_nonneg fun w hw ↦ mul_nonneg (by positivity) (sum_nonneg fun v hv ↦ sum_nonneg fun u hu ↦ by
          have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
          have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
          have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
          have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
          have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
            rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
              dsimp [RankCtx.b]; push_cast; ring]
            exact div_ne_zero (mul_ne_zero (pow_pos c.hm'_pos 3).ne'
              (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
          exact (asymP_pos hnz).le)
  obtain ⟨C2, hC2, h2⟩ := hterm2
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun R hR ↦ ?_⟩
  have h1R := h1 R hR
  have h2R := h2 R hR
  have hsum_eq : ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
      ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
        ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) =
      (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
          ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
            1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3)) +
      (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
          ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
            asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    simp_rw [← sum_add_distrib, ← mul_add, ← sum_add_distrib]
  dsimp only; rw [hsum_eq]; linarith


private theorem rank_quad (c : RankCtx) (depth : ℕ) : ∀ (N i j P : ℕ), 1 ≤ N → i < j →
    ((j + 1 : ℕ) : ℚ) / N ≤ 23 / 25 → 0 < P →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let p : ℝ := (P : ℝ) / 1000
      let aR : ℝ := c.Gsum R / c.Hsum R
      let xa : ℚ := (i : ℚ) / N
      let xb : ℚ := ((i + 1 : ℕ) : ℚ) / N
      let ya : ℚ := (j : ℚ) / N
      let yb : ℚ := ((j + 1 : ℕ) : ℚ) / N
      (quadInvReal depth N i j * (2 * p - aR) / p ^ 2 +
        quadSignedReal depth N i j P aR) * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ya yb w, ∑ u ∈ slice xa xb w,
            (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
  induction depth with
  | zero =>
    intro N i j P hN hij hjN hP
    simpa [quadInvReal, quadSignedReal] using rank_rect12 c N i j P hN hij hjN hP
  | succ d ih =>
    intro N i j P hN hij hjN hP
    by_cases hnear : isNearQuad N i j = true
    · have h2N : 1 ≤ 2 * N := by omega
      have hj_eq : ((2 * j + 1 + 1 : ℕ) : ℚ) / ((2 * N : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) / N := by
        push_cast; field_simp [(show (N : ℚ) ≠ 0 by exact_mod_cast (show N ≠ 0 by omega))]; ring
      have hj0_le : ((2 * j + 1 : ℕ) : ℚ) / ((2 * N : ℕ) : ℚ) ≤ 23 / 25 := by
        refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans (hj_eq.le.trans hjN)
        exact_mod_cast (show 2 * j + 1 ≤ 2 * j + 1 + 1 by omega)
      have hj1_le : ((2 * j + 1 + 1 : ℕ) : ℚ) / ((2 * N : ℕ) : ℚ) ≤ 23 / 25 := hj_eq.le.trans hjN
      obtain ⟨C00, hC00, h00⟩ := ih (2 * N) (2 * i) (2 * j) P h2N (by omega) hj0_le hP
      obtain ⟨C10, hC10, h10⟩ := ih (2 * N) (2 * i + 1) (2 * j) P h2N (by omega) hj0_le hP
      obtain ⟨C01, hC01, h01⟩ := ih (2 * N) (2 * i) (2 * j + 1) P h2N (by omega) hj1_le hP
      obtain ⟨C11, hC11, h11⟩ := ih (2 * N) (2 * i + 1) (2 * j + 1) P h2N (by omega) hj1_le hP
      refine ⟨C00 + C10 + C01 + C11, by linarith, fun R hR ↦ ?_⟩
      have hr00 := h00 R hR; have hr10 := h10 R hR; have hr01 := h01 R hR; have hr11 := h11 R hR
      unfold quadInvReal quadSignedReal; dsimp only
      simp only [ite_eq_left hnear]
      have hqsplit : ∀ (w : ℕ) (f : ℕ → ℕ → ℝ),
          ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
            ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w, f u v =
          (∑ v ∈ slice ((2 * j : ℚ) / (2 * N)) (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) w,
            ∑ u ∈ slice ((2 * i : ℚ) / (2 * N)) (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) w, f u v) +
          (∑ v ∈ slice ((2 * j : ℚ) / (2 * N)) (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) w,
            ∑ u ∈ slice (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) (((2 * i + 1 + 1 : ℕ) : ℚ) / (2 * N)) w, f u v) +
          (∑ v ∈ slice (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) (((2 * j + 1 + 1 : ℕ) : ℚ) / (2 * N)) w,
            ∑ u ∈ slice ((2 * i : ℚ) / (2 * N)) (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) w, f u v) +
          (∑ v ∈ slice (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) (((2 * j + 1 + 1 : ℕ) : ℚ) / (2 * N)) w,
            ∑ u ∈ slice (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) (((2 * i + 1 + 1 : ℕ) : ℚ) / (2 * N)) w, f u v) := by
        intro w f
        have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
        have hx := slice_partition (α := (2 * i : ℚ) / (2 * N)) (β := ((2 * i + 1 : ℕ) : ℚ) / (2 * N))
          (γ := ((2 * i + 1 + 1 : ℕ) : ℚ) / (2 * N))
          (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))
          (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)) w
        have hy := slice_partition (α := (2 * j : ℚ) / (2 * N)) (β := ((2 * j + 1 : ℕ) : ℚ) / (2 * N))
          (γ := ((2 * j + 1 + 1 : ℕ) : ℚ) / (2 * N))
          (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))
          (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)) w
        have hxa_eq : (2 * i : ℚ) / (2 * N) = (i : ℚ) / N := by field_simp [hNq.ne']
        have hxb_eq : ((2 * i + 1 + 1 : ℕ) : ℚ) / (2 * N) = ((i + 1 : ℕ) : ℚ) / N := by
          push_cast; field_simp [hNq.ne']; ring
        have hya_eq : (2 * j : ℚ) / (2 * N) = (j : ℚ) / N := by field_simp [hNq.ne']
        have hyb_eq : ((2 * j + 1 + 1 : ℕ) : ℚ) / (2 * N) = ((j + 1 : ℕ) : ℚ) / N := by
          push_cast; field_simp [hNq.ne']; ring
        rw [← hxa_eq, ← hxb_eq, ← hya_eq, ← hyb_eq, hx.1, hy.1,
          sum_union hy.2]
        simp_rw [sum_union hx.2, sum_add_distrib]
        ring
      have hsum_eq : ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / N) (((j + 1 : ℕ) : ℚ) / N) w,
            ∑ u ∈ slice ((i : ℚ) / N) (((i + 1 : ℕ) : ℚ) / N) w,
              (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) =
          (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ slice ((2 * j : ℚ) / (2 * N)) (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) w,
              ∑ u ∈ slice ((2 * i : ℚ) / (2 * N)) (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) w,
                (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) +
          (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ slice ((2 * j : ℚ) / (2 * N)) (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) w,
              ∑ u ∈ slice (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) (((2 * i + 1 + 1 : ℕ) : ℚ) / (2 * N)) w,
                (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) +
          (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ slice (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) (((2 * j + 1 + 1 : ℕ) : ℚ) / (2 * N)) w,
              ∑ u ∈ slice ((2 * i : ℚ) / (2 * N)) (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) w,
                (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) +
          (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ slice (((2 * j + 1 : ℕ) : ℚ) / (2 * N)) (((2 * j + 1 + 1 : ℕ) : ℚ) / (2 * N)) w,
              ∑ u ∈ slice (((2 * i + 1 : ℕ) : ℚ) / (2 * N)) (((2 * i + 1 + 1 : ℕ) : ℚ) / (2 * N)) w,
                (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) := by
        simp_rw [← sum_add_distrib, ← mul_add]
        exact sum_congr rfl fun w _ ↦ by rw [hqsplit w _]
      dsimp only at hr00 hr10 hr01 hr11 ⊢
      push_cast at hr00 hr10 hr01 hr11 hsum_eq ⊢
      rw [hsum_eq]
      have hadd_eq : ((quadInvReal d (2 * N) (2 * i) (2 * j) + quadInvReal d (2 * N) (2 * i + 1) (2 * j) +
            quadInvReal d (2 * N) (2 * i) (2 * j + 1) + quadInvReal d (2 * N) (2 * i + 1) (2 * j + 1)) *
            (2 * ((P : ℝ) / 1000) - c.Gsum R / c.Hsum R) / ((P : ℝ) / 1000) ^ 2 +
            (quadSignedReal d (2 * N) (2 * i) (2 * j) P (c.Gsum R / c.Hsum R) +
              quadSignedReal d (2 * N) (2 * i + 1) (2 * j) P (c.Gsum R / c.Hsum R) +
              quadSignedReal d (2 * N) (2 * i) (2 * j + 1) P (c.Gsum R / c.Hsum R) +
              quadSignedReal d (2 * N) (2 * i + 1) (2 * j + 1) P (c.Gsum R / c.Hsum R))) * c.Hsum R =
          (quadInvReal d (2 * N) (2 * i) (2 * j) * (2 * ((P : ℝ) / 1000) - c.Gsum R / c.Hsum R) / ((P : ℝ) / 1000) ^ 2 +
            quadSignedReal d (2 * N) (2 * i) (2 * j) P (c.Gsum R / c.Hsum R)) * c.Hsum R +
          (quadInvReal d (2 * N) (2 * i + 1) (2 * j) * (2 * ((P : ℝ) / 1000) - c.Gsum R / c.Hsum R) / ((P : ℝ) / 1000) ^ 2 +
            quadSignedReal d (2 * N) (2 * i + 1) (2 * j) P (c.Gsum R / c.Hsum R)) * c.Hsum R +
          (quadInvReal d (2 * N) (2 * i) (2 * j + 1) * (2 * ((P : ℝ) / 1000) - c.Gsum R / c.Hsum R) / ((P : ℝ) / 1000) ^ 2 +
            quadSignedReal d (2 * N) (2 * i) (2 * j + 1) P (c.Gsum R / c.Hsum R)) * c.Hsum R +
          (quadInvReal d (2 * N) (2 * i + 1) (2 * j + 1) * (2 * ((P : ℝ) / 1000) - c.Gsum R / c.Hsum R) / ((P : ℝ) / 1000) ^ 2 +
            quadSignedReal d (2 * N) (2 * i + 1) (2 * j + 1) P (c.Gsum R / c.Hsum R)) * c.Hsum R := by ring
      linarith [hr00, hr10, hr01, hr11, hadd_eq]
    · obtain ⟨C, hC, hleaf⟩ := rank_rect12 c N i j P hN hij hjN hP
      refine ⟨C, hC, fun R hR ↦ ?_⟩
      unfold quadInvReal quadSignedReal; dsimp only
      simp only [ite_eq_right hnear]
      exact hleaf R hR
-- Helper: Geometric tail strip lower bound for y ∈ (23/25, 1]

private lemma rank_tail_strip_pt (c : RankCtx) {w v : ℕ} {yj d0 dmin alpha beta : ℝ}
    (hw1 : 1 ≤ w) (hwK : c.K₁ ≤ w) (hvK : c.K₁ ≤ v) (hv_lt : v < w)
    (hyj_pos : 0 < yj) (hd0_pos : 0 < d0) (hdmin_pos : 0 < dmin)
    (hv_gt : yj * w < v) (hd_ge : dmin ≤ (c.b w - c.b v) / (w : ℝ) ^ 3)
    (hd0_piece3 : ¬ 3 * yj ^ 3 ≤ d0 ∧ ¬ yj ^ 3 ≤ bTwo ^ 3 * d0)
    (hα : alpha = (2 / 3) * Kstar * d0 ^ (-(5 / 3 : ℝ)) + d0 / (2 * yj ^ 8))
    (hβ : beta = (5 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) - 1 / yj ^ 2 + d0 ^ 2 / (4 * yj ^ 8)) :
    beta - alpha * (c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3) - 5 / 4 * ((c.K₁ : ℝ) / (w * dmin)) ≤
    (1 / (w : ℝ)) * ∑ u ∈ Ico 1 v,
      (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
  have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hv1 : 1 ≤ v := by have := c.hK₁_ge2; omega
  let d : ℝ := (c.b w - c.b v) / (w : ℝ) ^ 3
  have hd_eq : d = c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3 := by
    dsimp [d]; rw [show c.g w = c.b w from ite_eq_left hwK,
      show c.g v = c.b v from ite_eq_left hvK, sub_div]
  have hd_pos : 0 < d := hdmin_pos.trans_le hd_ge
  have hdrop_sub : ∑ u ∈ Ico c.K₁ v,
      (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) ≤
      ∑ u ∈ Ico 1 v,
      (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    refine sum_le_sum_of_subset_of_nonneg (fun u hu ↦ mem_Ico.mpr
      ⟨(show 1 ≤ c.K₁ by have := c.hK₁_ge2; omega).trans (mem_Ico.mp hu).1, (mem_Ico.mp hu).2⟩) fun u hu _ ↦ ?_
    have hu1 := (mem_Ico.mp hu).1
    have hd1 : 0 < (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 := by
      apply div_pos _ (pow_pos hwp 3)
      have h1 : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := Nat.cast_lt.mpr (c.ha_strict hv_lt)
      have h2 : (0 : ℝ) < Nat.cast (c.a u) := Nat.cast_pos.mpr (c.ha_pos hu1)
      have hm3 : (0 : ℝ) < c.m' ^ 3 := pow_pos c.hm'_pos 3
      dsimp [RankCtx.b]
      linarith [mul_lt_mul_of_pos_left h1 hm3, mul_pos hm3 h2]
    have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
      rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
        dsimp [RankCtx.b]; push_cast; ring]
      exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
        (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
    exact add_nonneg (by positivity) (asymP_pos hnz).le
  have hkern_pt : ∑ u ∈ Ico c.K₁ v,
      (1 / d) * Fkern' (((u : ℝ) / w) / d ^ (1 / 3 : ℝ)) ≤
      ∑ u ∈ Ico c.K₁ v,
      (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    refine sum_le_sum fun u hu ↦ ?_
    have huK := (mem_Ico.mp hu).1
    have hu1 : 1 ≤ u := by have := c.hK₁_ge2; omega
    have hxu_pos : 0 < (u : ℝ) / w := div_pos (Nat.cast_pos.mpr (by omega)) hwp
    have hX0 : 0 < c.b u / (w : ℝ) ^ 3 := div_pos (c.hb_pos hu1) (pow_pos hwp 3)
    have hXub : c.b u / (w : ℝ) ^ 3 ≤ ((u : ℝ) / w) ^ 3 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (c.hb_le_cube huK) (by positivity)
    have hne : c.b u / (w : ℝ) ^ 3 ≠ d := by
      intro he; dsimp [d] at he
      have he' : c.b u = c.b w - c.b v := by
        have := congrArg (· * (w : ℝ) ^ 3) he
        field_simp [hwp.ne'] at this; exact this
      have h0 : (Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) = 0 := by
        have : c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) = 0 := by
          dsimp [RankCtx.b] at he'; push_cast; linarith
        have := (mul_eq_zero.mp this).resolve_left ((pow_pos c.hm'_pos 3).ne')
        exact_mod_cast this
      exact c.ha_signed_ne_zero hu1 hv1 hw1 h0
    have hk := kernel_lower_Fkern' hxu_pos hd_pos hX0 hXub hne
    have heq1 : c.b u / (w : ℝ) ^ 3 + d = (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 := by dsimp [d]; ring
    have heq2 : c.b u / (w : ℝ) ^ 3 - d = (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 := by dsimp [d]; ring
    rwa [heq1, heq2] at hk
  have hriem := discrete_left_riemann (show 1 ≤ c.K₁ by have := c.hK₁_ge2; omega) hvK hv_lt.le hd_pos
  have hKerr : (c.K₁ : ℝ) / (w * d) ≤ (c.K₁ : ℝ) / (w * dmin) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg c.K₁) (mul_pos hwp hdmin_pos)
      (mul_le_mul_of_nonneg_left hd_ge hwp.le)
  have hmono := Hy_mono_y hyj_pos (show yj ≤ (v : ℝ) / w by rw [le_div_iff₀ hwp]; exact hv_gt.le) hd_pos
  have hconv := Hy_convex_tangent hyj_pos hd_pos hd0_pos
  have hHy_eq : Hy yj d0 =
      Kstar * d0 ^ (-(2 / 3 : ℝ)) - yj ^ (-2 : ℤ) - d0 ^ 2 / (4 * yj ^ 8) := by
    rw [Hy_eq_pieces hyj_pos hd0_pos, ite_eq_right hd0_piece3.1, ite_eq_right hd0_piece3.2]
  have hHy'_eq : Hy' yj d0 = -alpha := by
    unfold Hy'; rw [ite_eq_right hd0_piece3.1, ite_eq_right hd0_piece3.2]
    rw [hα]; ring
  have htan_eq : Hy yj d0 + Hy' yj d0 * (d - d0) = beta - alpha * d := by
    rw [hHy_eq, hHy'_eq]; exact tail_tan_eq Kstar yj d0 d alpha beta hd0_pos hα hβ
  have h1 := mul_le_mul_of_nonneg_left (hkern_pt.trans hdrop_sub) (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ))
  have hKerr' := mul_le_mul_of_nonneg_left hKerr (by norm_num : (0 : ℝ) ≤ 5 / 4)
  change Hy ((v : ℝ) / w) d - 5 / 4 * ((c.K₁ : ℝ) / (w * d)) ≤ _ at hriem
  rw [← hd_eq]
  linarith [hmono, hconv, htan_eq, h1, hKerr', hriem]

private theorem rank_tail_strip (c : RankCtx) (P : ℕ)
    (hp_lo : 960 / 1000 ≤ (P : ℝ) / 1000) (hp_hi : (P : ℝ) / 1000 ≤ 971 / 1000) (j : ℕ) :
    let p : ℝ := (P : ℝ) / 1000
    let tj : ℝ := tailH * tailR ^ j
    let yj : ℝ := 1 - tj
    let yj1 : ℝ := 1 - tailR * tj
    let dyj : ℝ := yj1 - yj
    let Cj : ℝ := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
    let d0 : ℝ := p * (1 - Cj)
    ∃ Cj' : ℝ, 0 ≤ Cj' ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let aR : ℝ := c.Gsum R / c.Hsum R
      dyj * (Kstar * d0 ^ (-(2 / 3 : ℝ)) * (5 * p - 2 * aR) / (3 * p) -
        1 / yj ^ 2 - (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8)) * c.Hsum R - Cj' ≤
      ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
  let p : ℝ := (P : ℝ) / 1000
  have hp : 0 < p := by dsimp [p] at hp_lo ⊢; linarith
  dsimp only
  have hya0 : (0 : ℚ) ≤ tailYQ j := (by norm_num : (0 : ℚ) ≤ 23 / 25).trans (tailYQ_ge j)
  have hyab : tailYQ j < tailYQ (j + 1) := tailYQ_lt j
  have hyb1 : tailYQ (j + 1) ≤ 1 := (tailYQ_lt1 (j + 1)).le
  obtain ⟨Cw, hCw, hw_s⟩ := slice_weighted_shift hya0 hyab hyb1 c.hW₀_ge1 c.hg_bd
  let tj : ℝ := tailH * tailR ^ j
  let yj : ℝ := 1 - tj
  let yj1 : ℝ := 1 - tailR * tj
  let dyj : ℝ := yj1 - yj
  let Cj : ℝ := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
  let d0 : ℝ := p * (1 - Cj)
  have htj_pos : 0 < tj := by dsimp [tj, tailH, tailR, tailQ]; positivity
  have htj_le : tj ≤ tailH := by
    dsimp [tj]
    exact mul_le_of_le_one_right (by unfold tailH; norm_num)
      (pow_le_one₀ (by unfold tailR tailQ; positivity) (by unfold tailR tailQ; norm_num))
  have hr_val : 97 / 100 ≤ tailR ∧ tailR ≤ 98 / 100 := by unfold tailR tailQ; norm_num
  have hyj_ge : tailY0 ≤ yj := by dsimp [yj]; unfold tailY0; have : tailH = 2 / 25 := rfl; linarith
  have hyj_pos : 0 < yj := by unfold tailY0 at hyj_ge; linarith
  have hdyj_eq : dyj = (1 - tailR) * tj := by dsimp [dyj, yj1, yj]; ring
  have hdyj_pos : 0 < dyj := by rw [hdyj_eq]; exact mul_pos (by linarith) htj_pos
  have h1mCj_eq : 1 - Cj =
      (3 / 2) * (1 + tailR) * tj * (1 - tailA1 * tj + tailA2 * tj ^ 2) := by
    dsimp [Cj]; rw [hdyj_eq]; dsimp [yj1, yj, tailA1, tailA2]
    have h1 : 1 - tailR ≠ 0 := by linarith
    have h2 : 1 + tailR ≠ 0 := by linarith
    field_simp [h1, h2, htj_pos.ne']
    ring
  have hA_poly : 0 < 1 - tailA1 * tj + tailA2 * tj ^ 2 ∧ 1 - tailA1 * tj + tailA2 * tj ^ 2 ≤ 1 := by
    have hA1 : 98 / 100 ≤ tailA1 ∧ tailA1 ≤ 99 / 100 := by unfold tailA1 tailR tailQ; norm_num
    have hA2 : 32 / 100 ≤ tailA2 ∧ tailA2 ≤ 34 / 100 := by unfold tailA2 tailR tailQ; norm_num
    have htj_h : tj ≤ 2 / 25 := by dsimp [tailH] at htj_le; exact htj_le
    constructor
    · have h1 : tailA1 * tj < 1 := by nlinarith [hA1.2, htj_h]
      have h2 : 0 ≤ tailA2 * tj ^ 2 := by nlinarith [hA2.1, sq_nonneg tj]
      linarith
    · have h0 : tailA2 * tj ≤ tailA1 := by nlinarith [hA1.1, hA2.2, htj_h]
      have hsub : 0 ≤ (tailA1 - tailA2 * tj) * tj := mul_nonneg (by linarith) htj_pos.le
      linarith
  have h1mCj_pos : 0 < 1 - Cj := by
    rw [h1mCj_eq]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) htj_pos) hA_poly.1
  have h1mCj_ub : 1 - Cj ≤ 3 * tj := by rw [h1mCj_eq]; nlinarith [hA_poly.2]
  have hd0_pos : 0 < d0 := mul_pos hp h1mCj_pos
  have hd0_piece3 : ¬ 3 * yj ^ 3 ≤ d0 ∧ ¬ yj ^ 3 ≤ bTwo ^ 3 * d0 := by
    have hyj_ge' : (23 / 25 : ℝ) ≤ yj := by unfold tailY0 at hyj_ge; exact hyj_ge
    have hy3 : (23 / 25 : ℝ) ^ 3 ≤ yj ^ 3 := pow_le_pow_left₀ (by norm_num) hyj_ge' 3
    have hb3 : bTwo ^ 3 ≤ (12925 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ bTwo_pos.le bTwo_hi 3
    have hd0_ub : d0 ≤ 3 * (2 / 25 : ℝ) := by
      dsimp [d0]
      have h1 : p ≤ 1 := by dsimp [p]; linarith [hp_hi]
      calc p * (1 - Cj) ≤ 1 * (3 * tj) := mul_le_mul h1 h1mCj_ub h1mCj_pos.le (by norm_num)
        _ ≤ 3 * (2 / 25) := by have : tailH = 2 / 25 := rfl; linarith [htj_le]
    have h2 : bTwo ^ 3 * d0 < yj ^ 3 := by nlinarith
    have h1 : d0 < 3 * yj ^ 3 := by nlinarith
    exact ⟨not_le.mpr h1, not_le.mpr h2⟩
  let dmin : ℝ := c.m' ^ 3 * (tailR * tj) ^ 3 / 81
  have hdmin_pos : 0 < dmin := by
    dsimp [dmin]
    exact div_pos (mul_pos (pow_pos c.hm'_pos 3) (pow_pos (mul_pos (by linarith) htj_pos) 3)) (by norm_num)
  let alpha : ℝ := (2 / 3) * Kstar * d0 ^ (-(5 / 3 : ℝ)) + d0 / (2 * yj ^ 8)
  have halpha_nn : 0 ≤ alpha := by
    dsimp [alpha]; have hK : 0 ≤ Kstar := by linarith [Kstar_ge]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg hd0_pos.le _)) (div_nonneg hd0_pos.le (by positivity))
  let beta : ℝ := (5 / 3) * Kstar * d0 ^ (-(2 / 3 : ℝ)) - 1 / yj ^ 2 + d0 ^ 2 / (4 * yj ^ 8)
  refine ⟨(|beta| + alpha) * 4 + alpha * Cw + 5 / 4 * ((c.K₁ : ℝ) / dmin) * 2, by positivity, ?_⟩
  intro R hR
  have hH_pos : 0 < c.Hsum R :=
    c.hH_pos hR
  have hs_c := slice_card_shift hya0 hyab.le hyb1 c.hW₀_ge1 R hR
  have hs_g := slice_card_g_shift hya0 hyab.le hyb1 c.hW₀_ge1 c.hg_bd R hR
  have hs_w := hw_s R hR
  have hdy_cast : ((tailYQ (j + 1) : ℝ) - (tailYQ j : ℝ)) = dyj := by
    rw [tailYQ_cast (j + 1), tailYQ_cast j]; dsimp [dyj, yj1, yj, tj]
    rw [pow_succ]; ring
  have hCy_cast : (((tailYQ (j + 1) : ℝ) ^ 4 - (tailYQ j : ℝ) ^ 4) / 4) = dyj * Cj := by
    rw [tailYQ_cast (j + 1), tailYQ_cast j]
    have heq1 : 1 - tailH * tailR ^ (j + 1) = yj1 := by dsimp [yj1, tj]; rw [pow_succ]; ring
    have heq0 : 1 - tailH * tailR ^ j = yj := rfl
    rw [heq1, heq0]; dsimp [Cj]; field_simp [hdyj_pos.ne']
  rw [hdy_cast] at hs_c hs_g
  rw [hCy_cast] at hs_w
  have hw_lb (w : ℕ) (hw : w ∈ Icc c.W₀ R) :
      beta * ((1 / (w : ℝ) ^ 2) * ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ)) -
      alpha * ((1 / (w : ℝ) ^ 2) * ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
      alpha * ((1 / (w : ℝ) ^ 2) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, c.g v / (w : ℝ) ^ 3) -
      5 / 4 * ((c.K₁ : ℝ) / dmin) * (1 / (w : ℝ) ^ 2) ≤
      (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
        (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    have hw1 : 1 ≤ w := c.hW₀_ge1.trans (mem_Icc.mp hw).1
    have hwK : c.K₁ ≤ w := c.hW₀_ge_K₁.trans (mem_Icc.mp hw).1
    have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hpt_v (v : ℕ) (hv : v ∈ slice (tailYQ j) (tailYQ (j + 1)) w) :
        beta - alpha * (c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3) - 5 / 4 * ((c.K₁ : ℝ) / (w * dmin)) ≤
        (1 / (w : ℝ)) * ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
      have hv_gt : yj * w < v := by
        have h1 := (mem_filter.mp hv).2.1
        rw [tailYQ_cast j] at h1; exact h1
      have hv_le : (v : ℝ) ≤ yj1 * w := by
        have h1 := (mem_filter.mp hv).2.2
        rw [tailYQ_cast (j + 1)] at h1; dsimp [yj1, tj]; rw [pow_succ] at h1; linarith
      have hv_lt : v < w := by
        have hy1 : yj1 < 1 := by dsimp [yj1]; linarith [mul_pos (show 0 < tailR by linarith) htj_pos]
        exact_mod_cast hv_le.trans_lt ((mul_lt_mul_of_pos_right hy1 hwp).trans_eq (one_mul _))
      have hvK : c.K₁ ≤ v := by
        have hW2 : 2 * c.K₁ ≤ w := c.hW₀_ge_2K₁.trans (mem_Icc.mp hw).1
        have h1 : (23 / 25 : ℝ) * w < v := by
          have hv1 := (mem_filter.mp hv).2.1
          have h2 : ((23 / 25 : ℚ) : ℝ) ≤ (tailYQ j : ℝ) := Rat.cast_le.mpr (tailYQ_ge j)
          push_cast at h2
          exact (mul_le_mul_of_nonneg_right h2 hwp.le).trans_lt hv1
        have h2 : (c.K₁ : ℝ) < v := by
          have : 2 * (c.K₁ : ℝ) ≤ w := by exact_mod_cast hW2
          linarith
        exact_mod_cast h2.le
      have hv1 : 1 ≤ v := by have := c.hK₁_ge2; omega
      have hd_ge : dmin ≤ (c.b w - c.b v) / (w : ℝ) ^ 3 := by
        have hdiff := c.ha_diff_cube hv1 hv_lt
        have hdiff_r : ((w : ℝ) - v) ^ 3 ≤ 81 * ((Nat.cast (c.a w) : ℝ) - (Nat.cast (c.a v) : ℝ)) := by
          have := (Nat.cast_le (α := ℝ)).mpr hdiff
          rw [Nat.cast_pow, Nat.cast_sub hv_lt.le, Nat.cast_mul,
            Nat.cast_sub (c.ha_strict hv_lt).le] at this
          exact_mod_cast this
        have hgap : tailR * tj * w ≤ (w : ℝ) - v := by dsimp [yj1] at hv_le; linarith
        have h1 : (tailR * tj) ^ 3 * (w : ℝ) ^ 3 ≤ 81 * ((Nat.cast (c.a w) : ℝ) - (Nat.cast (c.a v) : ℝ)) := by
          calc (tailR * tj) ^ 3 * (w : ℝ) ^ 3 = (tailR * tj * w) ^ 3 := by ring
            _ ≤ ((w : ℝ) - v) ^ 3 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) htj_pos.le) hwp.le) hgap 3
            _ ≤ 81 * ((Nat.cast (c.a w) : ℝ) - (Nat.cast (c.a v) : ℝ)) := hdiff_r
        dsimp [dmin, RankCtx.b]
        rw [div_le_div_iff₀ (by norm_num) (pow_pos hwp 3)]
        have hm3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg c.hm'_pos.le 3)
        linarith
      exact rank_tail_strip_pt c hw1 hwK hvK hv_lt hyj_pos hd0_pos hdmin_pos hv_gt hd_ge hd0_piece3 rfl rfl
    have hsum_v : (∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w,
          (beta - alpha * (c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3))) -
        (∑ _v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, 5 / 4 * ((c.K₁ : ℝ) / (w * dmin))) ≤
        (1 / (w : ℝ)) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_le_sum hpt_v
    have hdrop_k : ∑ _v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, 5 / 4 * ((c.K₁ : ℝ) / (w * dmin)) ≤
        5 / 4 * ((c.K₁ : ℝ) / dmin) := by
      simp only [sum_const, nsmul_eq_mul]
      have hsc : ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ) ≤ w := by exact_mod_cast slice_card_le_w
      calc ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ) * (5 / 4 * ((c.K₁ : ℝ) / (w * dmin)))
          ≤ (w : ℝ) * (5 / 4 * ((c.K₁ : ℝ) / (w * dmin))) :=
            mul_le_mul_of_nonneg_right hsc (by positivity)
        _ = 5 / 4 * ((c.K₁ : ℝ) / dmin) := by field_simp [hwp.ne', hdmin_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (show
      (∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, (beta - alpha * (c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3))) -
        5 / 4 * ((c.K₁ : ℝ) / dmin) ≤
      (1 / (w : ℝ)) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
        (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) by
        linarith [hsum_v, hdrop_k]) (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ) ^ 2)
    have hrew_l : (1 / (w : ℝ) ^ 2) * (∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w,
        (beta - alpha * (c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3))) =
        beta * ((1 / (w : ℝ) ^ 2) * ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ)) -
        alpha * ((1 / (w : ℝ) ^ 2) * ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
        alpha * ((1 / (w : ℝ) ^ 2) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, c.g v / (w : ℝ) ^ 3) := by
      have : ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w,
          (beta - alpha * (c.g w / (w : ℝ) ^ 3) + alpha * (c.g v / (w : ℝ) ^ 3)) =
          ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w,
          (beta - alpha * (c.g w / (w : ℝ) ^ 3 - c.g v / (w : ℝ) ^ 3)) :=
        sum_congr rfl fun v _ ↦ by ring
      rw [← this, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    have hrew_r : (1 / (w : ℝ) ^ 2) * ((1 / (w : ℝ)) *
        ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) =
        (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
      field_simp [hwp.ne']
    linarith
  have htot : beta * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 2) * ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ)) -
      alpha * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 2) * ((slice (tailYQ j) (tailYQ (j + 1)) w).card : ℝ) * (c.g w / (w : ℝ) ^ 3)) +
      alpha * (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 2) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, c.g v / (w : ℝ) ^ 3) -
      5 / 4 * ((c.K₁ : ℝ) / dmin) * (∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2) ≤
      ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
        (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum hw_lb)
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  have hsq2 : ∑ w ∈ Icc c.W₀ R, (1 : ℝ) / (w : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two c.W₀ R
  have hmain_eq := tail_main_eq Kstar p (c.Gsum R / c.Hsum R) yj Cj (c.Hsum R) (c.Gsum R)
    dyj d0 alpha beta hp hyj_pos hH_pos rfl rfl hd0_pos rfl rfl
  exact tail_strip_combine halpha_nn (Nat.cast_nonneg c.K₁) hdmin_pos htot hmain_eq hs_c hs_g hs_w hsq2

private theorem rank_tail_lower (c : RankCtx) (P T_P : ℕ)
    (hP : P = 960 ∧ T_P = 214997582 ∨ P = 971 ∧ T_P = 213370763) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      let p : ℝ := (P : ℝ) / 1000
      let aR : ℝ := c.Gsum R / c.Hsum R
      ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
        (5 * p - 2 * aR) / (3 * p) - (certErrRat : ℝ) / 100000) * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice (23 / 25) 1 w).erase w, ∑ u ∈ Ico 1 v,
            (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
  let p : ℝ := (P : ℝ) / 1000
  have hp_lo : 960 / 1000 ≤ p := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num [p]
  have hp_hi : p ≤ 971 / 1000 := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num [p]
  have hp : 0 < p := by linarith
  have hTP_nn : 0 ≤ (T_P : ℝ) / certS := by positivity
  have hTP_cube : ((T_P : ℝ) / certS) ^ 3 ≤
      4 * tailH / (9 * (1 + tailR) ^ 2 * p ^ 2) := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [p] using tail_TP1_le
    · simpa [p] using tail_TP2_le
  have hTP_le : (T_P : ℝ) / certS ≤
      (4 * tailH / (9 * (1 + tailR) ^ 2 * p ^ 2)) ^ (1 / 3 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ hTP_nn (by unfold tailH tailR tailQ; positivity) (by decide : 3 ≠ 0),
      ← Real.rpow_mul_natCast (by unfold tailH tailR tailQ; positivity)]
    norm_num
    exact hTP_cube
  choose Cstrip hCstrip_nn hCstrip using (rank_tail_strip c P hp_lo hp_hi)
  refine ⟨∑ j ∈ range tailM, Cstrip j, sum_nonneg fun j _ ↦ hCstrip_nn j, fun R hR ↦ ?_⟩
  dsimp only
  set aR := c.Gsum R / c.Hsum R
  have hH_pos : 0 < c.Hsum R :=
    c.hH_pos hR
  have haR_bd : 0 ≤ aR ∧ aR ≤ 1 := by
    constructor
    · exact div_nonneg (sum_nonneg fun w hw ↦ div_nonneg
        (c.hg_bd w (c.hW₀_ge1.trans (mem_Icc.mp hw).1)).1 (by positivity)) hH_pos.le
    · rw [div_le_one hH_pos]; dsimp [RankCtx.Gsum, RankCtx.Hsum]
      refine sum_le_sum fun w hw ↦ ?_
      have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      rw [show (1 : ℝ) / w = (w : ℝ) ^ 3 / (w : ℝ) ^ 4 by field_simp [hwp.ne']]
      exact div_le_div_of_nonneg_right (c.hg_bd w hw1).2 (by positivity)
  have h5p2a_nn : 0 ≤ 5 * p - 2 * aR := by linarith [hp_lo, haR_bd.2]
  have hpa_le1 : p * (2 * aR - p) ≤ 1 := by nlinarith [sq_nonneg (aR - p), haR_bd.1, haR_bd.2]
  have hsum_strips := sum_le_sum fun j (_hj : j ∈ range tailM) ↦ hCstrip j R hR
  rw [sum_sub_distrib] at hsum_strips
  have hRHS_le : ∑ j ∈ range tailM, ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ slice (tailYQ j) (tailYQ (j + 1)) w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) ≤
      ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ (slice (23 / 25) 1 w).erase w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    rw [sum_comm]
    refine sum_le_sum fun w hw ↦ ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpw : Set.PairwiseDisjoint (↑(range tailM) : Set ℕ) (fun j ↦ slice (tailYQ j) (tailYQ (j + 1)) w) := by
      intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]; rw [disjoint_left]; intro v h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : tailYQ (j₁ + 1) ≤ tailYQ j₂ := by
          have : ∀ k, j₁ + 1 ≤ k → tailYQ (j₁ + 1) ≤ tailYQ k := by
            intro k hk; induction k with
            | zero => omega
            | succ m ih =>
              by_cases he : j₁ + 1 = m + 1
              · rw [he]
              · exact (ih (by omega)).trans (tailYQ_lt m).le
          exact this j₂ (by omega)
        have h1' := (mem_filter.mp h1).2.2
        have h2' := (mem_filter.mp h2).2.1
        have hmr : (tailYQ (j₁ + 1) : ℝ) * w ≤ (tailYQ j₂ : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg w)
        linarith
      · have hm : tailYQ (j₂ + 1) ≤ tailYQ j₁ := by
          have : ∀ k, j₂ + 1 ≤ k → tailYQ (j₂ + 1) ≤ tailYQ k := by
            intro k hk; induction k with
            | zero => omega
            | succ m ih =>
              by_cases he : j₂ + 1 = m + 1
              · rw [he]
              · exact (ih (by omega)).trans (tailYQ_lt m).le
          exact this j₁ (by omega)
        have h1' := (mem_filter.mp h1).2.1
        have h2' := (mem_filter.mp h2).2.2
        have hmr : (tailYQ (j₂ + 1) : ℝ) * w ≤ (tailYQ j₁ : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg w)
        linarith
    rw [← sum_biUnion hpw]
    refine sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr ?_) fun v hv _ ↦ sum_nonneg fun u hu ↦ ?_
    · intro j _ v hvj
      have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hv1 := (mem_filter.mp hvj).2.1
      have hv2 := (mem_filter.mp hvj).2.2
      have hne_w : v ≠ w := by
        intro he; subst he
        have hlt1 : (tailYQ (j + 1) : ℝ) < 1 := by exact_mod_cast tailYQ_lt1 (j + 1)
        exact absurd ((mul_lt_mul_of_pos_right hlt1 hwp).trans_eq (one_mul _)) (not_lt.mpr hv2)
      refine mem_erase.mpr ⟨hne_w, mem_filter.mpr ⟨(mem_filter.mp hvj).1, ?_, ?_⟩⟩
      · have hle : ((23 / 25 : ℚ) : ℝ) ≤ (tailYQ j : ℝ) := Rat.cast_le.mpr (tailYQ_ge j)
        exact (mul_le_mul_of_nonneg_right hle hwp.le).trans_lt hv1
      · have hle : (tailYQ (j + 1) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr (tailYQ_lt1 (j + 1)).le
        exact hv2.trans ((mul_le_mul_of_nonneg_right hle hwp.le).trans_eq (by push_cast; ring))
    · have hv_mem := mem_erase.mp hv
      have hv_lt : v < w := lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp hv_mem.2).1).2 hv_mem.1
      have hv1 := (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1
      have hu1 := (mem_Ico.mp hu).1
      have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hd1 : 0 < (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 := by
        apply div_pos _ (pow_pos hwp 3)
        have : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict hv_lt
        have : (0 : ℝ) < Nat.cast (c.a u) := Nat.cast_pos.mpr (c.ha_pos hu1)
        dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
      have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
        rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
          dsimp [RankCtx.b]; push_cast; ring]
        exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
          (Int.cast_ne_zero.mpr (c.ha_signed_ne_zero hu1 hv1 hw1))) (pow_pos hwp 3).ne'
      exact add_nonneg (by positivity) (asymP_pos hnz).le
  have hgeom_lb := tail_geom_sum_le P T_P hP
  have herr_ub := tail_err_sum_le p aR hpa_le1
  have hK_geom : (certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) ≤
      Kstar * (tailGeomFin * ((T_P : ℝ) / certS)) := by
    have h1 : (certKrat : ℝ) / 10000 ≤ Kstar := by unfold certKrat; exact_mod_cast Kstar_ge
    have h2 : (certGrat : ℝ) / 100000 ≤ tailGeomFin := tailGeomFin_ge
    nlinarith [mul_le_mul h1 h2 (by unfold certGrat; positivity) (by linarith [Kstar_ge]), hTP_nn]
  have hmain_comb : ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
        (5 * p - 2 * aR) / (3 * p) - (certErrRat : ℝ) / 100000) * c.Hsum R ≤
      ∑ j ∈ range tailM,
        (let tj := tailH * tailR ^ j
         let yj := 1 - tj
         let yj1 := 1 - tailR * tj
         let dyj := yj1 - yj
         let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
         dyj * (Kstar * (p * (1 - Cj)) ^ (-(2 / 3 : ℝ)) * (5 * p - 2 * aR) / (3 * p) -
           1 / yj ^ 2 - (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8))) * c.Hsum R := by
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
    have hsplit_s : (∑ j ∈ range tailM,
        let tj := tailH * tailR ^ j
        let yj := 1 - tj
        let yj1 := 1 - tailR * tj
        let dyj := yj1 - yj
        let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
        dyj * (Kstar * (p * (1 - Cj)) ^ (-(2 / 3 : ℝ)) * (5 * p - 2 * aR) / (3 * p) -
          1 / yj ^ 2 - (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8))) =
        (Kstar * (5 * p - 2 * aR) / (3 * p)) * (∑ j ∈ range tailM,
          let tj := tailH * tailR ^ j
          let yj := 1 - tj
          let yj1 := 1 - tailR * tj
          let dyj := yj1 - yj
          let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
          dyj * (p * (1 - Cj)) ^ (-(2 / 3 : ℝ))) -
        (∑ j ∈ range tailM,
          let tj := tailH * tailR ^ j
          let yj := 1 - tj
          let yj1 := 1 - tailR * tj
          let dyj := yj1 - yj
          let Cj := (yj1 ^ 4 - yj ^ 4) / (4 * dyj)
          dyj * (1 / yj ^ 2 + (p * (2 * aR - p) * (1 - Cj) ^ 2) / (4 * yj ^ 8))) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ by ring
    rw [hsplit_s]
    have hK_nn : 0 ≤ Kstar * (5 * p - 2 * aR) / (3 * p) :=
      div_nonneg (mul_nonneg (by linarith [Kstar_ge]) h5p2a_nn) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hgeom_lb hK_nn
    have h2 := mul_le_mul_of_nonneg_left hK_geom (show 0 ≤ (5 * p - 2 * aR) / (3 * p) by positivity)
    have h2r : (5 * p - 2 * aR) / (3 * p) *
          ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS)) =
        (certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
          (5 * p - 2 * aR) / (3 * p) := by ring
    have h2l : (5 * p - 2 * aR) / (3 * p) * (Kstar * (tailGeomFin * ((T_P : ℝ) / certS))) =
        Kstar * (5 * p - 2 * aR) / (3 * p) * (tailGeomFin * ((T_P : ℝ) / certS)) := by ring
    linarith [herr_ub, h1, h2, h2r, h2l]
  linarith
-- Assemble complete lower bound for a given (P, T_P)

private theorem rank_term3_tot (c : RankCtx) (P : ℕ) (hP_pos : 0 < P) :
    let p : ℝ := (P : ℝ) / 1000
    ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ R : ℕ, c.W₀ ≤ R →
      (∑ j ∈ range certN0, (
        (∑ i ∈ range j,
          4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) +
        (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
              ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))))) *
        (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C3 ≤
      ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
  let p : ℝ := (P : ℝ) / 1000
  have hp : 0 < p := by dsimp [p]; positivity
  have h3_off (j : ℕ) (hj : j < certN0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
        let D0 : ℝ := 4 * (certN0 : ℝ) ^ 3
        let Cy : ℝ := ((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4
        (∑ i ∈ range j,
          let Cx : ℝ := ((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4
          D0 / ((certN0 : ℝ) ^ 2 * (D0 + Cy - Cx))) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
            ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
              1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
    have hstep (i : ℕ) (hi : i < j) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
          let D0 : ℝ := 4 * (certN0 : ℝ) ^ 3
          let Cy : ℝ := ((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4
          let Cx : ℝ := ((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4
          D0 / ((certN0 : ℝ) ^ 2 * (D0 + Cy - Cx)) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
          ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
      obtain ⟨C, hC, h⟩ := rank_rect3 c ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0)
        ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0)
        (by positivity) (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) (by norm_num [certN0]))
        (div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num [certN0]))
        (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) (by norm_num [certN0]))
        ((div_le_one (by norm_num [certN0])).mpr (by exact_mod_cast hj)) p hp
      refine ⟨C, hC, fun R hR ↦ ?_⟩
      have hR' := h R hR
      have heq : ((((i + 1 : ℕ) : ℚ) : ℝ) / certN0 - (i : ℝ) / certN0) *
          ((((j + 1 : ℕ) : ℚ) : ℝ) / certN0 - (j : ℝ) / certN0) *
          (2 * p - c.Gsum R / c.Hsum R) /
          (p ^ 2 * (1 + (((((j + 1 : ℕ) : ℚ) : ℝ) / certN0) ^ 4 - ((j : ℝ) / certN0) ^ 4) /
              (4 * ((((j + 1 : ℕ) : ℚ) : ℝ) / certN0 - (j : ℝ) / certN0)) -
            (((((i + 1 : ℕ) : ℚ) : ℝ) / certN0) ^ 4 - ((i : ℝ) / certN0) ^ 4) /
              (4 * ((((i + 1 : ℕ) : ℚ) : ℝ) / certN0 - (i : ℝ) / certN0)))) * c.Hsum R =
          4 * (certN0 : ℝ) ^ 3 /
            ((certN0 : ℝ) ^ 2 * (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4))) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R := by
        push_cast; have hN : (certN0 : ℝ) = 50 := by norm_num [certN0]
        rw [hN]; field_simp [hp.ne']; ring
      convert hR' using 1
      push_cast at heq ⊢; rw [heq]
    have hchoose_j : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
        (∑ i ∈ range j,
          4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
            ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
              1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
      have hall : ∀ i ∈ range j, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
          4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4))) *
            (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
          ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) :=
        fun i hi ↦ hstep i (mem_range.mp hi)
      have hfin : ∀ s : Finset ℕ, (∀ i ∈ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
          4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4))) *
            (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
          ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
          (∑ i ∈ s,
            4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
              (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
                (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) *
            (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
          ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ i ∈ s, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
        | insert x t hx ih =>
          obtain ⟨Cx, hCx, hxR⟩ := hs x (mem_insert_self x t)
          obtain ⟨Ct, hCt, htR⟩ := ih fun i hi ↦ hs i (mem_insert_of_mem hi)
          refine ⟨Cx + Ct, add_nonneg hCx hCt, fun R hR ↦ ?_⟩
          have h1 := hxR R hR; have h2 := htR R hR
          have hlin : ∀ (u v k d z : ℝ), (u + v) * k / d * z = u * k / d * z + v * k / d * z := fun _ _ _ _ _ ↦ by ring
          simp only [sum_insert hx, sum_add_distrib, mul_add]
          rw [hlin]
          linarith
      exact hfin (range j) hall
    exact hchoose_j
  -- Term 3 diagonal midpoint-split + Term 1 diagonal + Quadtree + Tail
  have h3_diag (j : ℕ) (hj : j < certN0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
        let N1 : ℝ := 2 * (certN0 : ℝ)
        let D1 : ℝ := 4 * N1 ^ 3
        let Cx0 : ℝ := (2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4
        let Cy1 : ℝ := (2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4
        (D1 / (N1 ^ 2 * (D1 + Cy1 - Cx0)) +
          D1 / (2 * N1 ^ 2 * (D1 + 2 * Cx0)) +
          D1 / (2 * N1 ^ 2 * (D1 + 2 * Cy1))) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
            ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
              1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
    let N1 : ℕ := 2 * certN0
    let a0 : ℚ := (2 * j : ℚ) / N1
    let a1 : ℚ := ((2 * j + 1 : ℕ) : ℚ) / N1
    let a2 : ℚ := ((2 * j + 2 : ℕ) : ℚ) / N1
    have hN1q : (0 : ℚ) < N1 := by norm_num [N1, certN0]
    obtain ⟨Cr, hCr, hrr⟩ := rank_rect3 c a0 a1 a1 a2 (by positivity)
      (div_lt_div_of_pos_right (by push_cast; linarith) hN1q) le_rfl
      (div_lt_div_of_pos_right (by push_cast; linarith) hN1q)
      ((div_le_one hN1q).mpr (by exact_mod_cast (show 2 * j + 2 ≤ 2 * certN0 by omega))) p hp
    obtain ⟨Cd0, hCd0, hd0⟩ := rank_diag3 c a0 a1 (by positivity)
      (div_lt_div_of_pos_right (by push_cast; linarith) hN1q)
      ((div_le_one hN1q).mpr (by exact_mod_cast (show 2 * j + 1 ≤ 2 * certN0 by omega))) p hp
    obtain ⟨Cd1, hCd1, hd1⟩ := rank_diag3 c a1 a2 (by positivity)
      (div_lt_div_of_pos_right (by push_cast; linarith) hN1q)
      ((div_le_one hN1q).mpr (by exact_mod_cast (show 2 * j + 2 ≤ 2 * certN0 by omega))) p hp
    refine ⟨Cr + Cd0 + Cd1, by linarith, fun R hR ↦ ?_⟩
    have hrR := hrr R hR; have h0R := hd0 R hR; have h1R := hd1 R hR
    have hsp (w : ℕ) :
        ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
          ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) =
        (∑ v ∈ (slice a1 a2 w).erase w, ∑ u ∈ slice a0 a1 w,
          1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
        (∑ v ∈ (slice a0 a1 w).erase w, ∑ u ∈ (slice a0 a1 w).filter (· < v),
          1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
        (∑ v ∈ (slice a1 a2 w).erase w, ∑ u ∈ (slice a1 a2 w).filter (· < v),
          1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) := by
      have hp_s := slice_partition (α := a0) (β := a1) (γ := a2)
        (div_le_div_of_nonneg_right (by push_cast; linarith) hN1q.le)
        (div_le_div_of_nonneg_right (by push_cast; linarith) hN1q.le) w
      have ha0_eq : a0 = (j : ℚ) / certN0 := by dsimp [a0, N1]; push_cast; field_simp [show (certN0 : ℚ) ≠ 0 by norm_num [certN0]]
      have ha2_eq : a2 = ((j + 1 : ℕ) : ℚ) / certN0 := by dsimp [a2, N1]; push_cast; field_simp [show (certN0 : ℚ) ≠ 0 by norm_num [certN0]]
      rw [← ha0_eq, ← ha2_eq, hp_s.1]
      have her : (slice a0 a1 w ∪ slice a1 a2 w).erase w =
          (slice a0 a1 w).erase w ∪ (slice a1 a2 w).erase w := by
        ext y; simp only [mem_erase, mem_union]; tauto
      have hd_e : Disjoint ((slice a0 a1 w).erase w) ((slice a1 a2 w).erase w) :=
        hp_s.2.mono (erase_subset _ _) (erase_subset _ _)
      rw [her, sum_union hd_e]
      have hlo : ∑ v ∈ (slice a0 a1 w).erase w,
          ∑ u ∈ (slice a0 a1 w ∪ slice a1 a2 w).filter (· < v),
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) =
          ∑ v ∈ (slice a0 a1 w).erase w,
          ∑ u ∈ (slice a0 a1 w).filter (· < v), 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
        refine sum_congr rfl fun v hv ↦ ?_
        have hf : (slice a0 a1 w ∪ slice a1 a2 w).filter (· < v) = (slice a0 a1 w).filter (· < v) := by
          ext u; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨h1 | h2, hlt⟩
            · exact ⟨h1, hlt⟩
            · have hv2 := (mem_filter.mp (mem_erase.mp hv).2).2.2
              have hu1 := (mem_filter.mp h2).2.1
              have : (u : ℝ) < v := by exact_mod_cast hlt
              linarith
          · rintro ⟨h1, hlt⟩; exact ⟨Or.inl h1, hlt⟩
        rw [hf]
      have hhi : ∑ v ∈ (slice a1 a2 w).erase w,
          ∑ u ∈ (slice a0 a1 w ∪ slice a1 a2 w).filter (· < v),
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) =
          (∑ v ∈ (slice a1 a2 w).erase w, ∑ u ∈ slice a0 a1 w,
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
          (∑ v ∈ (slice a1 a2 w).erase w, ∑ u ∈ (slice a1 a2 w).filter (· < v),
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v hv ↦ ?_
        have hf : (slice a0 a1 w ∪ slice a1 a2 w).filter (· < v) =
            slice a0 a1 w ∪ (slice a1 a2 w).filter (· < v) := by
          ext u; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨h1 | h2, hlt⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h2, hlt⟩
          · rintro (h1 | ⟨h2, hlt⟩)
            · have hu2 := (mem_filter.mp h1).2.2
              have hv1 := (mem_filter.mp (mem_erase.mp hv).2).2.1
              exact ⟨Or.inl h1, by exact_mod_cast (hu2.trans_lt hv1)⟩
            · exact ⟨Or.inr h2, hlt⟩
        rw [hf, sum_union (hp_s.2.mono subset_rfl (filter_subset ..))]
      rw [hlo, hhi]; ring
    have hsum_eq : ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
          ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
            1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) =
        (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ (slice a1 a2 w).erase w,
          ∑ u ∈ slice a0 a1 w, 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
        (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ (slice a0 a1 w).erase w,
          ∑ u ∈ (slice a0 a1 w).filter (· < v), 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
        (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ (slice a1 a2 w).erase w,
          ∑ u ∈ (slice a1 a2 w).filter (· < v), 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) := by
      simp_rw [← sum_add_distrib, ← mul_add]
      exact sum_congr rfl fun w _ ↦ by rw [hsp w]
    rw [hsum_eq]
    have halg_r : ((a1 : ℝ) - a0) * ((a2 : ℝ) - a1) /
        (1 + ((a2 : ℝ) ^ 4 - (a1 : ℝ) ^ 4) / (4 * ((a2 : ℝ) - a1)) -
          ((a1 : ℝ) ^ 4 - (a0 : ℝ) ^ 4) / (4 * ((a1 : ℝ) - a0))) =
        4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
          (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
            ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) := by
      dsimp [a0, a1, a2, N1]; push_cast
      have hN : (certN0 : ℝ) = 50 := by norm_num [certN0]
      rw [hN]; field_simp; ring
    have halg_0 : ((a1 : ℝ) - a0) ^ 2 / 2 /
        (1 + 2 * (((a1 : ℝ) ^ 4 - (a0 : ℝ) ^ 4) / (4 * ((a1 : ℝ) - a0)))) =
        4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
          (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) := by
      dsimp [a0, a1, N1]; push_cast
      have hN : (certN0 : ℝ) = 50 := by norm_num [certN0]
      rw [hN]; field_simp; ring
    have halg_1 : ((a2 : ℝ) - a1) ^ 2 / 2 /
        (1 + 2 * (((a2 : ℝ) ^ 4 - (a1 : ℝ) ^ 4) / (4 * ((a2 : ℝ) - a1)))) =
        4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
          (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4))) := by
      dsimp [a1, a2, N1]; push_cast
      have hN : (certN0 : ℝ) = 50 := by norm_num [certN0]
      rw [hN]; field_simp; ring
    dsimp only at hrR h0R h1R ⊢
    have hr_rw : ((a1 : ℝ) - a0) * ((a2 : ℝ) - a1) * (2 * p - c.Gsum R / c.Hsum R) /
        (p ^ 2 * (1 + ((a2 : ℝ) ^ 4 - (a1 : ℝ) ^ 4) / (4 * ((a2 : ℝ) - a1)) -
          ((a1 : ℝ) ^ 4 - (a0 : ℝ) ^ 4) / (4 * ((a1 : ℝ) - a0)))) =
        (((a1 : ℝ) - a0) * ((a2 : ℝ) - a1) /
          (1 + ((a2 : ℝ) ^ 4 - (a1 : ℝ) ^ 4) / (4 * ((a2 : ℝ) - a1)) -
            ((a1 : ℝ) ^ 4 - (a0 : ℝ) ^ 4) / (4 * ((a1 : ℝ) - a0)))) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 := by
      rw [mul_comm (p ^ 2), ← div_div]; ring
    have h0_rw : ((a1 : ℝ) - a0) ^ 2 / 2 * (2 * p - c.Gsum R / c.Hsum R) /
        (p ^ 2 * (1 + 2 * (((a1 : ℝ) ^ 4 - (a0 : ℝ) ^ 4) / (4 * ((a1 : ℝ) - a0))))) =
        (((a1 : ℝ) - a0) ^ 2 / 2 /
          (1 + 2 * (((a1 : ℝ) ^ 4 - (a0 : ℝ) ^ 4) / (4 * ((a1 : ℝ) - a0))))) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 := by
      rw [mul_comm (p ^ 2), ← div_div]; ring
    have h1_rw : ((a2 : ℝ) - a1) ^ 2 / 2 * (2 * p - c.Gsum R / c.Hsum R) /
        (p ^ 2 * (1 + 2 * (((a2 : ℝ) ^ 4 - (a1 : ℝ) ^ 4) / (4 * ((a2 : ℝ) - a1))))) =
        (((a2 : ℝ) - a1) ^ 2 / 2 /
          (1 + 2 * (((a2 : ℝ) ^ 4 - (a1 : ℝ) ^ 4) / (4 * ((a2 : ℝ) - a1))))) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 := by
      rw [mul_comm (p ^ 2), ← div_div]; ring
    rw [hr_rw, halg_r] at hrR
    rw [h0_rw, halg_0] at h0R
    rw [h1_rw, halg_1] at h1R
    have hlin3 : ∀ (u v w k d z : ℝ), (u + v + w) * k / d * z =
        u * k / d * z + v * k / d * z + w * k / d * z := fun _ _ _ _ _ _ ↦ by ring
    rw [hlin3]
    linarith
  -- Collect Term 3, Term 1 diag, Quadtree, Tail via finite induction (zero sorry)
  have h3_tot : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ R : ℕ, c.W₀ ≤ R →
      (∑ j ∈ range certN0, (
        (∑ i ∈ range j,
          4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) +
        (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
              ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))))) *
        (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C3 ≤
      ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
    obtain ⟨C3o, hC3o, h3o⟩ := fin_sum_lb c.W₀ (range certN0) _ _ (fun j hj ↦ h3_off j (mem_range.mp hj))
    obtain ⟨C3d, hC3d, h3d⟩ := fin_sum_lb c.W₀ (range certN0) _ _ (fun j hj ↦ h3_diag j (mem_range.mp hj))
    refine ⟨C3o + C3d, add_nonneg hC3o hC3d, fun R hR ↦ ?_⟩
    have ho := h3o R hR; have hd := h3d R hR
    have hLHS_eq : (∑ j ∈ range certN0, (
          (∑ i ∈ range j,
            4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
              (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
                (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) +
          (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
                ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
            4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
            4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))))) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R =
        (∑ j ∈ range certN0, (∑ i ∈ range j,
            4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
              (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
                (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) *
            (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R) +
        (∑ j ∈ range certN0,
          (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
                ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
            4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
            4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))) *
            (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R) := by
      rw [← sum_add_distrib, sum_mul, div_eq_mul_inv, sum_mul, sum_mul]
      refine sum_congr rfl fun j _ ↦ by ring
    have hRHS_le : (∑ j ∈ range certN0, ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
            ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
              1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
        (∑ j ∈ range certN0, ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
            ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
              1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
          1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
      rw [← sum_add_distrib]
      have hswap : ∀ j ∈ range certN0,
          (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
          (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) =
          ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ((∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) +
              (∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
                1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3))) := fun j _ ↦ by
        rw [← sum_add_distrib]; exact sum_congr rfl fun w _ ↦ by rw [← mul_add, ← sum_add_distrib]
      rw [sum_congr rfl hswap, sum_comm]
      refine sum_le_sum fun w hw ↦ ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hpw (m : ℕ) : Set.PairwiseDisjoint (↑(range m) : Set ℕ)
          (fun k ↦ slice ((k : ℚ) / certN0) (((k + 1 : ℕ) : ℚ) / certN0) w) := by
        intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [disjoint_left]; intro x h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((k₁ + 1 : ℕ) : ℝ) / certN0 * w ≤ (k₂ : ℝ) / certN0 * w :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by norm_num [certN0])) (Nat.cast_nonneg w)
          have h1' := (mem_filter.mp h1).2.2; have h2' := (mem_filter.mp h2).2.1
          push_cast at hle h1' h2'; linarith
        · have hle : ((k₂ + 1 : ℕ) : ℝ) / certN0 * w ≤ (k₁ : ℝ) / certN0 * w :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hgt) (by norm_num [certN0])) (Nat.cast_nonneg w)
          have h1' := (mem_filter.mp h1).2.1; have h2' := (mem_filter.mp h2).2.2
          push_cast at hle h1' h2'; linarith
      have hpw_e : Set.PairwiseDisjoint (↑(range certN0) : Set ℕ)
          (fun j ↦ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w) :=
        fun j₁ h1 j₂ h2 hne ↦ (hpw certN0 h1 h2 hne).mono (erase_subset _ _) (erase_subset _ _)
      have hnn3 (v u : ℕ) (hv : v ∈ Ico 1 w) (hu : u ∈ Ico 1 v) :
          0 ≤ 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
        have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by have := (mem_Icc.mp hw).1; have := c.hW₀_ge1; omega)
        have : (Nat.cast (c.a u) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict ((mem_Ico.mp hu).2.trans (mem_Ico.mp hv).2)
        have : (0 : ℝ) < c.a v := Nat.cast_pos.mpr (c.ha_pos (mem_Ico.mp hv).1)
        exact div_nonneg zero_le_one (div_nonneg (by dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]) (by positivity))
      calc _ ≤ ∑ j ∈ range certN0,
            ∑ v ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w,
              ∑ u ∈ Ico 1 v, 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
            refine sum_le_sum fun j hj ↦ sum_le_sum fun v hv ↦ ?_
            have hv_mem := mem_erase.mp hv
            have hv_lt : v < w := lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp hv_mem.2).1).2 hv_mem.1
            have hv1 := (mem_Icc.mp (mem_filter.mp hv_mem.2).1).1
            rw [← sum_biUnion (hpw j)]
            have hdisj : Disjoint
                ((range j).biUnion fun i ↦ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w)
                ((slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v)) := by
              rw [disjoint_left]; intro u h1 h2
              obtain ⟨i, hi, hui⟩ := mem_biUnion.mp h1
              have hle : ((i + 1 : ℕ) : ℝ) / certN0 * w ≤ (j : ℝ) / certN0 * w :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                  (by exact_mod_cast (mem_range.mp hi)) (by norm_num [certN0])) (Nat.cast_nonneg w)
              have hu1 := (mem_filter.mp hui).2.2
              have hu2 := (mem_filter.mp (mem_filter.mp h2).1).2.1
              push_cast at hle hu1 hu2; linarith
            rw [← sum_union hdisj]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun u hu _ ↦ hnn3 v u (mem_Ico.mpr ⟨hv1, hv_lt⟩) hu
            intro u hu
            rcases mem_union.mp hu with h1 | h2
            · obtain ⟨i, hi, hui⟩ := mem_biUnion.mp h1
              have hu1 := (mem_Icc.mp (mem_filter.mp hui).1).1
              have hle : ((i + 1 : ℕ) : ℝ) / certN0 * w ≤ (j : ℝ) / certN0 * w :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                  (by exact_mod_cast (mem_range.mp hi)) (by norm_num [certN0])) (Nat.cast_nonneg w)
              have hu2 := (mem_filter.mp hui).2.2
              have hv2 := (mem_filter.mp hv_mem.2).2.1
              push_cast at hle hu2 hv2
              exact mem_Ico.mpr ⟨hu1, by exact_mod_cast (show (u : ℝ) < v by linarith)⟩
            · exact mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp h2).1).1).1, (mem_filter.mp h2).2⟩
        _ = ∑ v ∈ (range certN0).biUnion
              (fun j ↦ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).erase w),
              ∑ u ∈ Ico 1 v, 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := (sum_biUnion hpw_e).symm
        _ ≤ ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v, 1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3) := by
            refine sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr ?_) fun v hv _ ↦ sum_nonneg fun u hu ↦ hnn3 v u hv hu
            intro j _ v hvj
            have hm := mem_erase.mp hvj
            exact mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp hm.2).1).1,
              lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp hm.2).1).2 hm.1⟩
    linarith
  exact h3_tot


private theorem rank_total_lb_for (c : RankCtx) (P T_P : ℕ)
    (hP : P = 960 ∧ T_P = 214997582 ∨ P = 971 ∧ T_P = 213370763) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
      FReal P T_P (c.Gsum R / c.Hsum R) * c.Hsum R - C ≤ c.Total R := by
  have hP_pos : 0 < P := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  let p : ℝ := (P : ℝ) / 1000
  have hp : 0 < p := by dsimp [p]; positivity
  -- Term 3 off-diagonal rectangles (i < j < certN0)
  have h1d (j : ℕ) (hj : j < certJmax) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
        1 / (2 * (certN0 : ℝ) ^ 2) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
            ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
              1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) := by
    obtain ⟨C, hC, h⟩ := rank_diag1 c ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0)
      (by positivity)
      (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) (by norm_num [certN0]))
      ((div_lt_one (by norm_num [certN0])).mpr
        (by dsimp [certJmax, certN0] at hj ⊢; exact_mod_cast (show j + 1 < 50 by omega))) p hp
    refine ⟨C, hC, fun R hR ↦ ?_⟩
    have hR' := h R hR
    have heq : ((((j + 1 : ℕ) : ℚ) : ℝ) / certN0 - (j : ℝ) / certN0) ^ 2 / 2 =
        1 / (2 * (certN0 : ℝ) ^ 2) := by push_cast; ring
    dsimp only at hR'
    push_cast at hR' heq ⊢
    rw [heq] at hR'
    exact hR'
  obtain ⟨C1d, hC1d, h1d_tot⟩ := fin_sum_lb c.W₀ (range certJmax) _ _ (fun j hj ↦ h1d j (mem_range.mp hj))
  have hq_row (j : ℕ) (hj : j < certJmax) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, c.W₀ ≤ R →
        (∑ i ∈ range j, (quadInvReal 2 certN0 i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 +
          quadSignedReal 2 certN0 i j P (c.Gsum R / c.Hsum R))) * c.Hsum R - C ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
            ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
              (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    obtain ⟨Cj, hCj, h⟩ := fin_sum_lb c.W₀ (range j)
      (fun i R ↦ (quadInvReal 2 certN0 i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 +
        quadSignedReal 2 certN0 i j P (c.Gsum R / c.Hsum R)) * c.Hsum R)
      (fun i R ↦ ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
        ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
          ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
            (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)))
      (fun i hi ↦ rank_quad c 2 certN0 i j P (by decide) (mem_range.mp hi)
        (by
          dsimp [certJmax, certN0] at hj ⊢
          have : ((j + 1 : ℕ) : ℚ) ≤ 46 := by exact_mod_cast (show j + 1 ≤ 46 by omega)
          linarith) hP_pos)
    refine ⟨Cj, hCj, fun R hR ↦ ?_⟩
    have hR' := h R hR
    rw [← sum_mul] at hR'
    refine hR'.trans_eq ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ ↦ by rw [← mul_sum]; congr 1; exact sum_comm
  obtain ⟨Cq, hCq, hq_tot⟩ := fin_sum_lb c.W₀ (range certJmax) _ _ (fun j hj ↦ hq_row j (mem_range.mp hj))
  obtain ⟨C3, hC3, h3T⟩ := rank_term3_tot c P hP_pos
  obtain ⟨Ctail, hCtail, htail⟩ := rank_tail_lower c P T_P hP
  refine ⟨C3 + C1d + Cq + Ctail, by linarith, fun R hR ↦ ?_⟩
  have h3R := h3T R hR; have h1dR := h1d_tot R hR; have hqR := hq_tot R hR; have htR := htail R hR
  have h12_comb : (∑ j ∈ range certJmax,
          1 / (2 * (certN0 : ℝ) ^ 2) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R) +
        (∑ j ∈ range certJmax,
          (∑ i ∈ range j, (quadInvReal 2 certN0 i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 +
            quadSignedReal 2 certN0 i j P (c.Gsum R / c.Hsum R))) * c.Hsum R) +
        ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
          (5 * p - 2 * (c.Gsum R / c.Hsum R)) / (3 * p) - (certErrRat : ℝ) / 100000) * c.Hsum R -
        (C1d + Cq + Ctail) ≤
      ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
        (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
    have hRHS_12 : (∑ j ∈ range certJmax, ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
            ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
              1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3)) +
        (∑ j ∈ range certJmax, ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
            ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
              (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) +
        (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) *
          ∑ v ∈ (slice (23 / 25) 1 w).erase w, ∑ u ∈ Ico 1 v,
            (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) ≤
        ∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
          (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
      rw [sum_comm (s := range certJmax), sum_comm (s := range certJmax),
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun w hw ↦ ?_
      rw [← mul_sum, ← mul_sum, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hw1 := c.hW₀_ge1.trans (mem_Icc.mp hw).1
      have hwp : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hnn12 (v u : ℕ) (hv : v ∈ Ico 1 w) (hu : u ∈ Ico 1 v) :
          0 ≤ 1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) ∧
          0 ≤ asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3) := by
        have hd1 : 0 < (c.b w - c.b v + c.b u) / (w : ℝ) ^ 3 := by
          apply div_pos _ (pow_pos hwp 3)
          have : (Nat.cast (c.a v) : ℝ) < (Nat.cast (c.a w) : ℝ) := by exact_mod_cast c.ha_strict (mem_Ico.mp hv).2
          have : (0 : ℝ) < c.a u := Nat.cast_pos.mpr (c.ha_pos (mem_Ico.mp hu).1)
          dsimp [RankCtx.b]; nlinarith [pow_pos c.hm'_pos 3]
        have hnz : (c.b u + c.b v - c.b w) / (w : ℝ) ^ 3 ≠ 0 := by
          rw [show c.b u + c.b v - c.b w = c.m' ^ 3 * (((Nat.cast (c.a u) : ℤ) + (Nat.cast (c.a v) : ℤ) - (Nat.cast (c.a w) : ℤ) : ℤ) : ℝ) by
            dsimp [RankCtx.b]; push_cast; ring]
          exact div_ne_zero (mul_ne_zero ((pow_pos c.hm'_pos 3).ne')
            (by exact_mod_cast c.ha_signed_ne_zero (mem_Ico.mp hu).1 (mem_Ico.mp hv).1 hw1))
            (pow_pos hwp 3).ne'
        exact ⟨by positivity, (asymP_pos hnz).le⟩
      have hpw (m : ℕ) : Set.PairwiseDisjoint (↑(range m) : Set ℕ)
          (fun k ↦ slice ((k : ℚ) / certN0) (((k + 1 : ℕ) : ℚ) / certN0) w) := by
        intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [disjoint_left]; intro x h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((k₁ + 1 : ℕ) : ℝ) / certN0 * w ≤ (k₂ : ℝ) / certN0 * w :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (by exact_mod_cast hlt) (by norm_num [certN0])) (Nat.cast_nonneg w)
          have h1' := (mem_filter.mp h1).2.2; have h2' := (mem_filter.mp h2).2.1
          push_cast at hle h1' h2'; linarith
        · have hle : ((k₂ + 1 : ℕ) : ℝ) / certN0 * w ≤ (k₁ : ℝ) / certN0 * w :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (by exact_mod_cast hgt) (by norm_num [certN0])) (Nat.cast_nonneg w)
          have h1' := (mem_filter.mp h1).2.1; have h2' := (mem_filter.mp h2).2.2
          push_cast at hle h1' h2'; linarith
      have hlo_le : (∑ j ∈ range certJmax,
            ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
              ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
                1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3)) +
          (∑ j ∈ range certJmax,
            ∑ v ∈ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w,
              ∑ i ∈ range j, ∑ u ∈ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w,
                (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) ≤
          ∑ v ∈ (range certJmax).biUnion
            (fun j ↦ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w),
            ∑ u ∈ Ico 1 v,
              (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) := by
        rw [← sum_add_distrib, sum_biUnion (hpw certJmax)]
        refine sum_le_sum fun j hj ↦ ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun v hv ↦ ?_
        have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
        have hv_lt : v < w := by
          have h1 := (mem_filter.mp hv).2.2
          have h2 : (((j + 1 : ℕ) : ℚ) : ℝ) / certN0 < 1 := by
            have := mem_range.mp hj; dsimp [certJmax, certN0] at this ⊢; push_cast
            have : (j : ℝ) + 1 ≤ 46 := by exact_mod_cast this
            linarith
          push_cast at h1 h2; exact_mod_cast (show (v : ℝ) < w by nlinarith)
        have h1_lift : ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
            1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) ≤
            ∑ u ∈ (slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v),
            (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3)) :=
          sum_le_sum fun u hu ↦ by
            have hu1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
            have := (hnn12 v u (mem_Ico.mpr ⟨hv1, hv_lt⟩) (mem_Ico.mpr ⟨hu1, (mem_filter.mp hu).2⟩)).2
            linarith
        refine (add_le_add h1_lift le_rfl).trans ?_
        rw [← sum_biUnion (hpw j)]
        have hdisj : Disjoint
            ((slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w).filter (· < v))
            ((range j).biUnion fun i ↦ slice ((i : ℚ) / certN0) (((i + 1 : ℕ) : ℚ) / certN0) w) := by
          rw [disjoint_right]; intro u h1 h2
          obtain ⟨i, hi, hui⟩ := mem_biUnion.mp h1
          have hle : ((i + 1 : ℕ) : ℝ) / certN0 * w ≤ (j : ℝ) / certN0 * w :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (by exact_mod_cast (mem_range.mp hi)) (by norm_num [certN0])) (Nat.cast_nonneg w)
          have hu1 := (mem_filter.mp hui).2.2
          have hu2 := (mem_filter.mp (mem_filter.mp h2).1).2.1
          push_cast at hle hu1 hu2; linarith
        rw [← sum_union hdisj]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun u hu _ ↦
          add_nonneg (hnn12 v u (mem_Ico.mpr ⟨hv1, hv_lt⟩) hu).1
            (hnn12 v u (mem_Ico.mpr ⟨hv1, hv_lt⟩) hu).2
        intro u hu; rcases mem_union.mp hu with h1 | h2
        · exact mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp h1).1).1).1, (mem_filter.mp h1).2⟩
        · obtain ⟨i, hi, hui⟩ := mem_biUnion.mp h2
          have hu1 := (mem_Icc.mp (mem_filter.mp hui).1).1
          have hle : ((i + 1 : ℕ) : ℝ) / certN0 * w ≤ (j : ℝ) / certN0 * w :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (by exact_mod_cast (mem_range.mp hi)) (by norm_num [certN0])) (Nat.cast_nonneg w)
          have hu2 := (mem_filter.mp hui).2.2
          have hv2 := (mem_filter.mp hv).2.1
          push_cast at hle hu2 hv2
          exact mem_Ico.mpr ⟨hu1, by exact_mod_cast (show (u : ℝ) < v by linarith)⟩
      have hdisj_v : Disjoint
          ((range certJmax).biUnion fun j ↦ slice ((j : ℚ) / certN0) (((j + 1 : ℕ) : ℚ) / certN0) w)
          ((slice (23 / 25) 1 w).erase w) := by
        rw [disjoint_left]; intro v h1 h2
        obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp h1
        have hv1 := (mem_filter.mp hvj).2.2
        have hv2 := (mem_filter.mp (mem_erase.mp h2).2).2.1
        have hle : (((j + 1 : ℕ) : ℚ) : ℝ) / certN0 ≤ 23 / 25 := by
          have := mem_range.mp hj; dsimp [certJmax, certN0] at this ⊢; push_cast
          have : (j : ℝ) + 1 ≤ 46 := by exact_mod_cast this
          linarith
        push_cast at hle hv1 hv2
        nlinarith [Nat.cast_nonneg (α := ℝ) w]
      refine (add_le_add hlo_le le_rfl).trans ?_
      rw [← sum_union hdisj_v]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun v hv _ ↦ sum_nonneg fun u hu ↦
        add_nonneg (hnn12 v u hv hu).1 (hnn12 v u hv hu).2
      intro v hv; rcases mem_union.mp hv with h1 | h2
      · obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp h1
        have hv1 := (mem_Icc.mp (mem_filter.mp hvj).1).1
        have h2 := (mem_filter.mp hvj).2.2
        have hlt : (((j + 1 : ℕ) : ℚ) : ℝ) / certN0 < 1 := by
          have := mem_range.mp hj; dsimp [certJmax, certN0] at this ⊢; push_cast
          have : (j : ℝ) + 1 ≤ 46 := by exact_mod_cast this
          linarith
        push_cast at h2 hlt
        exact mem_Ico.mpr ⟨hv1, by exact_mod_cast (show (v : ℝ) < w by nlinarith)⟩
      · have hm := mem_erase.mp h2
        exact mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp hm.2).1).1,
          lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp hm.2).1).2 hm.1⟩
    linarith
  have hTotal_split : c.Total R =
      (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
        (1 / ((c.b w - c.b v + c.b u) / (w : ℝ) ^ 3) + asymP ((c.b u + c.b v - c.b w) / (w : ℝ) ^ 3))) +
      (∑ w ∈ Icc c.W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v,
        1 / ((c.b w + c.b v - c.b u) / (w : ℝ) ^ 3)) := by
    dsimp [RankCtx.Total, RankCtx.T3]; rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ ↦ by
      rw [← mul_add, ← sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun v _ ↦ by rw [← sum_add_distrib])
  have hFReal_eq : FReal P T_P (c.Gsum R / c.Hsum R) * c.Hsum R =
      (∑ j ∈ range certN0, (
        (∑ i ∈ range j,
          4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) +
        (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
              ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
          4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
            (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))))) *
        (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R +
      (∑ j ∈ range certJmax,
        1 / (2 * (certN0 : ℝ) ^ 2) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R) +
      (∑ j ∈ range certJmax,
        (∑ i ∈ range j, (quadInvReal 2 certN0 i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 +
          quadSignedReal 2 certN0 i j P (c.Gsum R / c.Hsum R))) * c.Hsum R) +
      ((certKrat : ℝ) / 10000 * ((certGrat : ℝ) / 100000) * ((T_P : ℝ) / certS) *
        (5 * p - 2 * (c.Gsum R / c.Hsum R)) / (3 * p) - (certErrRat : ℝ) / 100000) * c.Hsum R := by
    unfold FReal inv3RowReal; dsimp only
    have hsp_i : ∑ j ∈ range certN0,
        ((∑ i ∈ range j, 4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
            (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
              (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) +
          (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
                ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
            4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
            4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
              (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))) +
          (if j < certJmax then (1 : ℝ) / (2 * (certN0 : ℝ) ^ 2) else 0)) =
        (∑ j ∈ range certN0,
          ((∑ i ∈ range j, 4 * (certN0 : ℝ) ^ 3 / ((certN0 : ℝ) ^ 2 *
              (4 * (certN0 : ℝ) ^ 3 + (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) -
                (((i : ℝ) + 1) ^ 4 - (i : ℝ) ^ 4)))) +
            (4 * (2 * (certN0 : ℝ)) ^ 3 / ((2 * (certN0 : ℝ)) ^ 2 *
                (4 * (2 * (certN0 : ℝ)) ^ 3 + ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4) -
                  ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
              4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
                (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 1) ^ 4 - (2 * (j : ℝ)) ^ 4))) +
              4 * (2 * (certN0 : ℝ)) ^ 3 / (2 * (2 * (certN0 : ℝ)) ^ 2 *
                (4 * (2 * (certN0 : ℝ)) ^ 3 + 2 * ((2 * (j : ℝ) + 2) ^ 4 - (2 * (j : ℝ) + 1) ^ 4)))))) +
        (∑ j ∈ range certJmax, (1 : ℝ) / (2 * (certN0 : ℝ) ^ 2)) := by
      rw [sum_add_distrib]; congr 1
      rw [← sum_filter]; congr 1
    rw [hsp_i]
    have hq_sp : ∑ j ∈ range certJmax,
        (∑ i ∈ range j, (quadInvReal 2 certN0 i j * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 +
          quadSignedReal 2 certN0 i j P (c.Gsum R / c.Hsum R))) * c.Hsum R =
        (∑ j ∈ range certJmax, ∑ i ∈ range j, quadInvReal 2 certN0 i j) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R +
        (∑ j ∈ range certJmax, ∑ i ∈ range j,
          quadSignedReal 2 certN0 i j P (c.Gsum R / c.Hsum R)) * c.Hsum R := by
      rw [← sum_mul, ← add_mul]; congr 1
      simp_rw [div_eq_mul_inv, sum_mul]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ sum_add_distrib
    have h1d_sp : ∑ j ∈ range certJmax,
        1 / (2 * (certN0 : ℝ) ^ 2) * (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R =
        (∑ j ∈ range certJmax, (1 : ℝ) / (2 * (certN0 : ℝ) ^ 2)) *
          (2 * p - c.Gsum R / c.Hsum R) / p ^ 2 * c.Hsum R := by
      simp_rw [div_eq_mul_inv, sum_mul]
    rw [hq_sp, h1d_sp]; dsimp [p]; ring
  linarith

/-- **Unconditional rank-deficit bound for Erdős #41.**
For every `B₃` set `A ⊆ ℕ` (unique unordered triple sums, repetitions allowed),
`liminf_{N → ∞} A(N) / N^(1/3) < 1129 / 1000`. -/
theorem liminf_lt_1129 {A : Set ℕ} (hA : NtupleCondition A 3) :
    Filter.atTop.liminf
      (fun N : ℕ ↦ (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ)) < 1129 / 1000 := by
  by_contra hnot
  have hlim : (1129 / 1000 : ℝ) ≤ Filter.atTop.liminf (ratio A) := not_lt.mp hnot
  let m₀ : ℝ := 112895 / 100000
  let m' : ℝ := 11289 / 10000
  have hm'_pos : 0 < m' := by norm_num [m']
  have hm₀_lt : m₀ < Filter.atTop.liminf (ratio A) := lt_of_lt_of_le (by norm_num [m₀]) hlim
  have hev : ∀ᶠ N : ℕ in Filter.atTop, m₀ < ratio A N :=
    Filter.eventually_lt_of_lt_liminf hm₀_lt
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (ratio_nonneg A))⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hgrow (N : ℕ) (hN : N₀ ≤ N) : m₀ ^ 3 * (N : ℝ) ≤ (tally A N : ℝ) ^ 3 := by
    have hlt := hN₀ N hN
    have hc : m₀ ^ 3 < (tally A N : ℝ) ^ 3 / N := by
      rw [← ratio_cube]
      exact pow_lt_pow_left₀ hlt (by norm_num [m₀]) (by decide : 3 ≠ 0)
    by_cases h0 : N = 0
    · subst h0; simp
    · rw [lt_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))] at hc
      linarith
  have hA_inf : A.Infinite := by
    intro hfin
    let M : ℕ := max N₀ (⌈((A.ncard : ℝ) ^ 3 + 1) / m₀ ^ 3⌉₊)
    have h1 := hgrow M (le_max_left ..)
    have h2 : tally A M ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_left hfin
    have h3 : (tally A M : ℝ) ^ 3 ≤ (A.ncard : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h2) 3
    have h4 : ((A.ncard : ℝ) ^ 3 + 1) / m₀ ^ 3 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right N₀ _))
    have h5 : (A.ncard : ℝ) ^ 3 + 1 ≤ m₀ ^ 3 * (M : ℝ) := by
      have := (div_le_iff₀ (by norm_num [m₀] : 0 < m₀ ^ 3)).mp h4; linarith
    linarith
  classical
  have hex : ∃ x : ℕ, x ∈ A := hA_inf.nonempty
  let a₀ : ℕ := Nat.find hex
  have ha₀_mem : a₀ ∈ A := Nat.find_spec hex
  have ha₀_min : ∀ x ∈ A, a₀ ≤ x := fun x hx ↦ Nat.find_min' hex hx
  let A' : Set ℕ := {x : ℕ | x + a₀ ∈ A}
  have hA' : NtupleCondition A' 3 := ntuple_shift hA a₀
  have h0_mem : 0 ∈ A' := by simpa [A'] using ha₀_mem
  have hnext (prev : ℕ) : ∃ x : ℕ, prev < x ∧ x ∈ A' := by
    have hsub : A' ⊆ Set.Icc 0 prev → False := fun hle ↦ by
      have hfin' : A'.Finite := (Set.finite_Icc 0 prev).subset hle
      have hmaps : Set.MapsTo (fun x : ℕ ↦ x - a₀) A A' := fun x hx ↦ by
        change x - a₀ + a₀ ∈ A
        rwa [Nat.sub_add_cancel (ha₀_min x hx)]
      have hinj : Set.InjOn (fun x : ℕ ↦ x - a₀) A := fun x hx y hy he ↦ by
        have hx' := ha₀_min x hx; have hy' := ha₀_min y hy; dsimp at he; omega
      exact hA_inf (hfin'.of_injOn hmaps hinj)
    by_contra! hall
    exact hsub fun x hx ↦ ⟨Nat.zero_le x, not_lt.mp fun hgt ↦ hall x hgt hx⟩
  let a : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ sInf {x : ℕ | prev < x ∧ x ∈ A'}) k
  have ha_zero : a 0 = 0 := rfl
  have ha_step (k : ℕ) : a k < a (k + 1) ∧ a (k + 1) ∈ A' :=
    Nat.sInf_mem (show {x : ℕ | a k < x ∧ x ∈ A'}.Nonempty from hnext (a k))
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k ↦ (ha_step k).1
  have ha_mem (k : ℕ) : a k ∈ A' := by
    cases k with
    | zero => exact h0_mem
    | succ m => exact (ha_step m).2
  have ha_pos {k : ℕ} (hk : 1 ≤ k) : 0 < a k := by
    have : a 0 < a k := ha_strict (show 0 < k by omega)
    omega
  have ha_id (k : ℕ) : k ≤ a k := ha_strict.id_le k
  have ha_cover (k x : ℕ) (hx : x ∈ A') (hle : x ≤ a k) : ∃ j ≤ k, a j = x := by
    induction k with
    | zero => exact ⟨0, le_rfl, by omega⟩
    | succ m ih =>
      rcases le_or_gt x (a m) with hm | hgt
      · obtain ⟨j, hj, he⟩ := ih hm; exact ⟨j, by omega, he⟩
      · have hmin : a (m + 1) ≤ x := Nat.sInf_le ⟨hgt, hx⟩
        exact ⟨m + 1, le_rfl, by omega⟩
  have htally_le (k : ℕ) : tally A (a k + a₀) ≤ k + 1 := by
    have hsub : A ∩ Set.Icc 1 (a k + a₀) ⊆ ((range (k + 1)).image fun j ↦ a j + a₀ : Finset ℕ) := by
      intro x ⟨hxA, _, hxhi⟩
      have hge := ha₀_min x hxA
      have hxA' : x - a₀ ∈ A' := by
        change x - a₀ + a₀ ∈ A; rwa [Nat.sub_add_cancel hge]
      obtain ⟨j, hj, he⟩ := ha_cover k (x - a₀) hxA' (by omega)
      exact mem_coe.mpr (mem_image.mpr ⟨j, mem_range.mpr (by omega), by omega⟩)
    calc tally A (a k + a₀)
        ≤ (((range (k + 1)).image fun j ↦ a j + a₀ : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((range (k + 1)).image fun j ↦ a j + a₀).card := Set.ncard_coe_finset _
      _ ≤ (range (k + 1)).card := card_image_le
      _ = k + 1 := card_range _
  have ha_diff_cube {v w : ℕ} (hv : 1 ≤ v) (hvw : v < w) :
      (w - v) ^ 3 ≤ 81 * (a w - a v) := by
    let S := (Ioc v w).image a
    have hS_card : S.card = w - v := by
      rw [card_image_of_injective _ ha_strict.injective, Nat.card_Ioc]
    have hS_in : ∀ x ∈ S, x ∈ A' ∧ a v + 1 ≤ x ∧ x < (a v + 1) + (a w - a v) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hj
      have hlt : a v < a j := ha_strict h1
      have hle : a j ≤ a w := ha_strict.monotone h2
      exact ⟨ha_mem j, by omega, by omega⟩
    rw [← hS_card]
    exact card_cube_of_Ico hA' hS_in
  let K₁ : ℕ := max N₀ 23000
  have hK₁_ge2 : 2 ≤ K₁ := by dsimp [K₁]; omega
  let b : ℕ → ℝ := fun k ↦ m' ^ 3 * Nat.cast (a k)
  let r : ℕ → ℝ := fun k ↦ b k / (k : ℝ) ^ 3
  have hb_nonneg (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hb_pos {k : ℕ} (hk : 1 ≤ k) : 0 < b k := by
    dsimp [b]
    exact mul_pos (by norm_num [m']) (Nat.cast_pos.mpr (ha_pos hk))
  have hb_le_cube {k : ℕ} (hk : K₁ ≤ k) : b k ≤ (k : ℝ) ^ 3 := by
    have hkN : N₀ ≤ a k + a₀ := by
      have := ha_id k; have : N₀ ≤ K₁ := le_max_left ..; omega
    have h1 := hgrow (a k + a₀) hkN
    have h2 : (tally A (a k + a₀) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast htally_le k
    have h3 : (tally A (a k + a₀) : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
    have h4 : m₀ ^ 3 * (Nat.cast (a k) : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by
      have : (Nat.cast (a k) : ℝ) ≤ ((a k + a₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right ..
      nlinarith [show 0 < m₀ ^ 3 by norm_num [m₀]]
    have h5 : m' * ((k : ℝ) + 1) ≤ m₀ * (k : ℝ) := by
      have : (23000 : ℝ) ≤ k := by exact_mod_cast ((le_max_right N₀ 23000).trans hk)
      dsimp [m', m₀]; linarith
    have h6 : m' ^ 3 * ((k : ℝ) + 1) ^ 3 ≤ m₀ ^ 3 * (k : ℝ) ^ 3 := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h5 3
    have h7 : m₀ ^ 3 * (m' ^ 3 * (Nat.cast (a k) : ℝ)) ≤ m₀ ^ 3 * (k : ℝ) ^ 3 := by
      calc m₀ ^ 3 * (m' ^ 3 * (Nat.cast (a k) : ℝ))
          = m' ^ 3 * (m₀ ^ 3 * (Nat.cast (a k) : ℝ)) := by ring
        _ ≤ m' ^ 3 * ((k : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left h4 (by norm_num [m'])
        _ ≤ m₀ ^ 3 * (k : ℝ) ^ 3 := h6
    exact le_of_mul_le_mul_left h7 (by norm_num [m₀])
  -- Define clipped g k := if K₁ ≤ k then b k else 0 so 0 ≤ g k ≤ k^3 for ALL k ≥ 1!
  let g : ℕ → ℝ := fun k ↦ if K₁ ≤ k then b k else 0
  have hg_bd (k : ℕ) (_hk : 1 ≤ k) : 0 ≤ g k ∧ g k ≤ (k : ℝ) ^ 3 := by
    dsimp [g]; split_ifs with h
    · exact ⟨hb_nonneg k, hb_le_cube h⟩
    · exact ⟨le_rfl, by positivity⟩
  have ha_signed_inj :
      Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ (Nat.cast (a t.1) : ℤ) + (Nat.cast (a t.2.1) : ℤ) - (Nat.cast (a t.2.2) : ℤ))
        {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
          t.1 < t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} := by
    rintro ⟨i, j, k⟩ hi ⟨i', j', k'⟩ hi' he
    obtain ⟨_, _, _, hij, hik, hjk⟩ := hi
    obtain ⟨_, _, _, hi'j', hi'k', hj'k'⟩ := hi'
    dsimp at he
    have hsum : a i + a j + a k' = a i' + a j' + a k := by omega
    have hm : ({a i, a j, a k'} : Multiset ℕ) = {a i', a j', a k} := by
      apply hA'
      · simpa using And.intro (ha_mem i) (And.intro (ha_mem j) (ha_mem k'))
      · simpa using And.intro (ha_mem i') (And.intro (ha_mem j') (ha_mem k))
      · simp
      · simp
      · simpa [add_assoc] using hsum
    have hmem : a k ∈ ({a i, a j, a k'} : Multiset ℕ) :=
      hm.symm ▸ (by simp : a k ∈ ({a i', a j', a k} : Multiset ℕ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hkk' : k = k' := by
      rcases hmem with h1 | h2 | h3
      · exact absurd (ha_strict.injective h1).symm hik
      · exact absurd (ha_strict.injective h2).symm hjk
      · exact ha_strict.injective h3
    subst hkk'
    have hmem_i : a i ∈ ({a i', a j', a k} : Multiset ℕ) :=
      hm ▸ (by simp : a i ∈ ({a i, a j, a k} : Multiset ℕ))
    have hmem_j : a j ∈ ({a i', a j', a k} : Multiset ℕ) :=
      hm ▸ (by simp : a j ∈ ({a i, a j, a k} : Multiset ℕ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem_i hmem_j
    have h1 : i = i' ∨ i = j' := by
      rcases hmem_i with h | h | h
      · left; exact ha_strict.injective h
      · right; exact ha_strict.injective h
      · exact absurd (ha_strict.injective h) hik
    have h2 : j = i' ∨ j = j' := by
      rcases hmem_j with h | h | h
      · left; exact ha_strict.injective h
      · right; exact ha_strict.injective h
      · exact absurd (ha_strict.injective h) hjk
    have hii' : i = i' := by
      dsimp at hij hi'j'
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | omega
    have hjj' : j = j' := by
      dsimp at hij hi'j'
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | omega
    subst hii' hjj'; rfl
  have ha_signed_ne_zero {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
      (Nat.cast (a i) : ℤ) + (Nat.cast (a j) : ℤ) - (Nat.cast (a k) : ℤ) ≠ 0 := by
    intro h0
    have hsum : a i + a j + 0 = a k + 0 + 0 := by omega
    have hm : ({a i, a j, 0} : Multiset ℕ) = {a k, 0, 0} := by
      apply hA'
      · simpa using And.intro (ha_mem i) (And.intro (ha_mem j) h0_mem)
      · simpa using And.intro (ha_mem k) (And.intro h0_mem h0_mem)
      · simp
      · simp
      · simpa [add_assoc] using hsum
    have hmem : a i ∈ ({a k, 0, 0} : Multiset ℕ) :=
      hm ▸ (by simp : a i ∈ ({a i, a j, 0} : Multiset ℕ))
    have hmem2 : a j ∈ ({a k, 0, 0} : Multiset ℕ) :=
      hm ▸ (by simp : a j ∈ ({a i, a j, 0} : Multiset ℕ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem hmem2
    have hpi := ha_pos hi; have hpj := ha_pos hj
    have hai : a i = a k := by omega
    have haj : a j = a k := by omega
    have : (Nat.cast (a i) : ℤ) + (Nat.cast (a j) : ℤ) - (Nat.cast (a k) : ℤ) = (Nat.cast (a k) : ℤ) := by omega
    have hpk := ha_pos hk
    omega
  -- Window start W₀ := max (2 * K₁) 100
  let W₀ : ℕ := max (2 * K₁) 100
  have hW₀_ge_K₁ : K₁ ≤ W₀ := by dsimp [W₀]; omega
  have hW₀_ge1 : 1 ≤ W₀ := by dsimp [W₀]; omega
  let Hsum (R : ℕ) : ℝ := ∑ w ∈ Icc W₀ R, (1 : ℝ) / w
  let Gsum (R : ℕ) : ℝ := ∑ w ∈ Icc W₀ R, g w / (w : ℝ) ^ 4
  let T3 (u v w : ℕ) : ℝ :=
    1 / ((b w - b v + b u) / (w : ℝ) ^ 3) +
    asymP ((b u + b v - b w) / (w : ℝ) ^ 3) +
    1 / ((b w + b v - b u) / (w : ℝ) ^ 3)
  let Total (R : ℕ) : ℝ :=
    ∑ w ∈ Icc W₀ R, (1 / (w : ℝ) ^ 3) * ∑ v ∈ Ico 1 w, ∑ u ∈ Ico 1 v, T3 u v w
  -- Step A: Upper bound on Total R
  let ctx : RankCtx := {
    m' := m'
    hm'_pos := hm'_pos
    a := a
    ha_strict := ha_strict
    ha_pos := ha_pos
    ha_diff_cube := ha_diff_cube
    ha_signed_inj := ha_signed_inj
    ha_signed_ne_zero := ha_signed_ne_zero
    K₁ := K₁
    W₀ := W₀
    hK₁_ge2 := hK₁_ge2
    hW₀_ge_2K₁ := le_max_left ..
    hW₀_ge1 := hW₀_ge1
    hb_le_cube := hb_le_cube
  }
  obtain ⟨C_up, hCup, hU⟩ := rank_total_ub ctx
  obtain ⟨C960, hC960, h960⟩ := rank_total_lb_for ctx 960 214997582 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨C971, hC971, h971⟩ := rank_total_lb_for ctx 971 213370763 (Or.inr ⟨rfl, rfl⟩)
  let C_lo : ℝ := max C960 C971
  have hClo : 0 ≤ C_lo := hC960.trans (le_max_left ..)
  have hL (R : ℕ) (hR : W₀ ≤ R) :
      ((certTarget : ℝ) / certS) * ctx.Hsum R - C_lo ≤ ctx.Total R := by
    have hH_pos := ctx.hH_pos hR
    have haR_bd := ctx.hG_div_H_bd hR
    rcases FReal_gt_target haR_bd.1 haR_bd.2 with h1 | h2
    · have := h960 R hR
      linarith [mul_lt_mul_of_pos_right h1 hH_pos, le_max_left C960 C971]
    · have := h971 R hR
      linarith [mul_lt_mul_of_pos_right h2 hH_pos, le_max_right C960 C971]
  -- Pick R large enough that (C_up + C_lo) / Hsum R < 4 / 10000
  let R : ℕ := max W₀ (⌈(W₀ : ℝ) * Real.exp ((C_up + C_lo + 1) * 10000 / 4)⌉₊)
  have hWR : W₀ ≤ R := le_max_left ..
  have hH_big : (C_up + C_lo + 1) * 10000 / 4 ≤ ctx.Hsum R := by
    have hlog := sum_inv_Icc_lower hW₀_ge1 hWR
    have hR1 : (W₀ : ℝ) * Real.exp ((C_up + C_lo + 1) * 10000 / 4) ≤ (R : ℝ) + 1 := by
      have h1 : (W₀ : ℝ) * Real.exp ((C_up + C_lo + 1) * 10000 / 4) ≤
          (⌈(W₀ : ℝ) * Real.exp ((C_up + C_lo + 1) * 10000 / 4)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(W₀ : ℝ) * Real.exp ((C_up + C_lo + 1) * 10000 / 4)⌉₊ : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (le_max_right W₀ _)
      linarith
    have hWp : (0 : ℝ) < W₀ := Nat.cast_pos.mpr (by omega)
    have h2 := Real.log_le_log (mul_pos hWp (Real.exp_pos _)) hR1
    rw [Real.log_mul hWp.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    dsimp [RankCtx.Hsum, ctx]; linarith
  have hU_R := hU R hWR
  have hL_R := hL R hWR
  have hgap := liminf_lt_1129_aux
  have hH_pos : 0 < ctx.Hsum R := by linarith
  have hcomb : ((certTarget : ℝ) / certS - 15 / (4 * m' ^ 3)) * ctx.Hsum R ≤ C_up + C_lo := by
    dsimp [ctx, m'] at hU_R; linarith
  have hlt_mul : (4 / 10000 : ℝ) * ctx.Hsum R < ((certTarget : ℝ) / certS - 15 / (4 * m' ^ 3)) * ctx.Hsum R :=
    mul_lt_mul_of_pos_right (by dsimp [m']; linarith) hH_pos
  linarith

end Erdos41
