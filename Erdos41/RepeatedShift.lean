module

public import Erdos41.Capacity

/-! A non-gap can repeatedly occur as a difference of pair sums.
The extension uses widely separated points, not critical-size blocks. -/

@[expose] public section
namespace Erdos41

variable {A : Set ℕ} {M g h : ℕ}

private theorem pair_cancel (ha : NtupleCondition A 3) {x y u v : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (he : x+y = u+v) : ({x,y} : Multiset ℕ) = {u,v} := by
  have eq : ({x,x,y} : Multiset ℕ) = {x,u,v} := by
    apply ha
    · simp [hx,hy]
    · simp [hx,hu,hv]
    · simp
    · simp
    · simp [he]
  exact (Multiset.cons_inj_right x).mp eq

private def extendPair (A : Set ℕ) (M g : ℕ) : Set ℕ :=
  {x | x ∈ A ∨ x = 10*M ∨ x = 10*M+g}

private theorem add_pair (ha : NtupleCondition A 3)
    (cap : ∀ x ∈ A, x ≤ M) (pos : 0 < g) (le : g ≤ M)
    (safe : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+y+g ≠ u+v)
    (twice : ∀ x ∈ A, ∀ u ∈ A, x+2*g ≠ u) :
    NtupleCondition (extendPair A M g) 3 := by
  have bounds (x : ℕ) (hx : x ∈ extendPair A M g) :
      x ≤ M ∨ (10*M ≤ x ∧ x ≤ 11*M) := by
    rcases hx with hx|hx|hx
    · exact Or.inl (cap x hx)
    · omega
    · omega
  have lo (x : ℕ) (hx : x ∈ extendPair A M g) (hl : x ≤ M) : x ∈ A := by
    rcases hx with hx|hx|hx
    · exact hx
    · omega
    · omega
  have hi (x : ℕ) (hx : x ∈ extendPair A M g) (hl : M < x) :
      x = 10*M ∨ x = 10*M+g :=
    Or.resolve_left hx (fun h ↦ hl.not_ge (cap x h))
  have gap (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) : x+g ≠ y := by
    have := safe x hx x hx x hx y hy
    omega
  intro I J hI hJ ci cj he
  obtain ⟨x,y,z,hxy,hyz,rfl⟩ := ordered_triple ci
  obtain ⟨u,v,w,huv,hvw,rfl⟩ := ordered_triple cj
  simp at hI hJ
  obtain ⟨hx,hy,hz⟩ := hI
  obtain ⟨hu,hv,hw⟩ := hJ
  have eq : x+y+z = u+v+w := by simpa [add_assoc] using he
  -- The high pair occupies [10M,11M]. Equal triples use it equally often.
  have bz := bounds z hz
  have bw := bounds w hw
  by_cases iz : z ≤ M
  · have iw : w ≤ M := by omega
    apply ha _ _ _ _ ci cj he
    · simp [lo x hx (by omega), lo y hy (by omega), lo z hz iz]
    · simp [lo u hu (by omega), lo v hv (by omega), lo w hw iw]
  have zw := hi z hz (by omega)
  have wz := hi w hw (by omega)
  have by' := bounds y hy
  have bv := bounds v hv
  by_cases iy : y ≤ M
  · have iv : v ≤ M := by omega
    have ax := lo x hx (by omega)
    have ay := lo y hy iy
    have au := lo u hu (by omega)
    have av := lo v hv iv
    have ez : z = w := by
      have := safe x ax y ay u au v av
      have := safe u au v av x ax y ay
      omega
    have ep := pair_cancel ha ax ay au av (by omega)
    have mem : x ∈ ({u,v} : Multiset ℕ) := ep ▸ (by simp : x ∈ ({x,y} : Multiset ℕ))
    simp at mem
    rw [ez, show x = u by omega, show y = v by omega]
  have yv := hi y hy (by omega)
  have vy := hi v hv (by omega)
  have bx := bounds x hx
  have bu := bounds u hu
  by_cases ix : x ≤ M
  · have ax := lo x hx ix
    have au := lo u hu (by omega)
    have := gap x ax u au
    have := gap u au x ax
    have := twice x ax u au
    have := twice u au x ax
    have ex : x = u := by omega
    rw [ex, show y = v by omega, show z = w by omega]
  have xu := hi x hx (by omega)
  have ux := hi u hu (by omega)
  rw [show x = u by omega, show y = v by omega, show z = w by omega]

/-- Given a missing positive difference h, adjoin four new points above M.
Their pair sums realize h while h is still missing among differences. -/
theorem repeat_non_gap (ha : NtupleCondition A 3) (cap : ∀ x ∈ A, x ≤ M)
    (pos : 0 < h) (le : h ≤ M) (miss : ∀ x ∈ A, ∀ y ∈ A, x+h ≠ y) :
    ∃ B : Set ℕ, A ⊆ B ∧ NtupleCondition B 3 ∧ (∀ x ∈ B, x ≤ 2005*M) ∧
      (∀ x ∈ B, ∀ y ∈ B, x+h ≠ y) ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        M < a ∧ a < b ∧ b < c ∧ c < d ∧ b+c+h = a+d := by
  let S := extendPair A (10*M) (4*M)
  have hs : NtupleCondition S 3 := by
    apply add_pair ha (fun x hx ↦ by have := cap x hx; omega) (by omega) (by omega)
    · intro x _ y _ u hu v hv
      have := cap u hu
      have := cap v hv
      omega
    · intro x _ u hu
      have := cap u hu
      omega
  have shape (x : ℕ) (hx : x ∈ S) : x ≤ M ∨ x = 100*M ∨ x = 104*M := by
    rcases hx with hx|hx|hx
    · exact Or.inl (cap x hx)
    · omega
    · omega
  have smiss (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) : x+h ≠ y := by
    rcases hx with hx|hx|hx
    · have := cap x hx
      rcases hy with hy|hy|hy
      · exact miss x hx y hy
      · omega
      · omega
    · have := shape y hy; omega
    · have := shape y hy; omega
  let B := extendPair S (200*M) (4*M+h)
  have hb : NtupleCondition B 3 := by
    apply add_pair hs (fun x hx ↦ by have := shape x hx; omega) (by omega) (by omega)
    · intro x hx y hy u hu v hv
      have := smiss x hx u hu
      have := smiss x hx v hv
      have := smiss y hy u hu
      have := smiss y hy v hv
      have := shape x hx
      have := shape y hy
      have := shape u hu
      have := shape v hv
      omega
    · intro x hx u hu
      have := shape x hx
      have := shape u hu
      omega
  refine ⟨B,fun _ hx ↦ Or.inl (Or.inl hx),hb,?_,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx|hx
    · have := shape x hx; omega
    · omega
    · omega
  · intro x hx y hy
    rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
    · exact smiss x hx y hy
    · have := shape x hx; omega
    · have := shape x hx; omega
    · have := shape y hy; omega
    · omega
    · omega
    · have := shape y hy; omega
    · omega
    · omega
  · exact ⟨_,Or.inl (Or.inr (Or.inl rfl)),_,Or.inl (Or.inr (Or.inr rfl)),
      _,Or.inr (Or.inl rfl),_,Or.inr (Or.inr rfl),by omega⟩

/-- Even infinitely many disjoint witnesses for the same shift need not
produce a triple collision. There is no lower density claim. -/
theorem infinite_repeated_shift (ha : NtupleCondition A 3) (cap : ∀ x ∈ A, x ≤ M)
    (pos : 0 < h) (le : h ≤ M) (miss : ∀ x ∈ A, ∀ y ∈ A, x+h ≠ y) :
    ∃ B : Set ℕ, A ⊆ B ∧ NtupleCondition B 3 ∧ B.Infinite ∧
      (∀ x ∈ B, ∀ y ∈ B, x+h ≠ y) ∧
      ∀ n : ℕ, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        n < a ∧ a < b ∧ b < c ∧ c < d ∧ b+c+h = a+d := by
  classical
  let State := {p : Set ℕ × ℕ // NtupleCondition p.1 3 ∧ (∀ x ∈ p.1, x ≤ p.2) ∧
    h ≤ p.2 ∧ ∀ x ∈ p.1, ∀ y ∈ p.1, x+h ≠ y}
  have step (s : State) : ∃ t : State, s.val.1 ⊆ t.val.1 ∧ s.val.2 < t.val.2 ∧
      ∃ a ∈ t.val.1, ∃ b ∈ t.val.1, ∃ c ∈ t.val.1, ∃ d ∈ t.val.1,
        s.val.2 < a ∧ a < b ∧ b < c ∧ c < d ∧ b+c+h = a+d := by
    obtain ⟨hs,hc,hl,hm⟩ := s.property
    obtain ⟨B,sub,hb,bd,ng,w⟩ := repeat_non_gap hs hc pos hl hm
    exact ⟨⟨(B,2005*s.val.2),hb,bd,by dsimp; omega,ng⟩,sub,by dsimp; omega,w⟩
  choose nextS hs using step
  let start : State := ⟨(A,M),ha,cap,le,miss⟩
  let seq (n : ℕ) := nextS^[n] start
  have succ (n : ℕ) : seq (n+1) = nextS (seq n) := Function.iterate_succ_apply' ..
  let S (n : ℕ) := (seq n).val.1
  have mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    unfold S
    rw [succ]
    exact (hs (seq n)).1
  have grow : StrictMono (fun n ↦ (seq n).val.2) := strictMono_nat_of_lt_succ fun n ↦ by
    rw [succ]
    exact (hs (seq n)).2.1
  let B := ⋃ n, S n
  have inc (n : ℕ) : S n ⊆ B := Set.subset_iUnion S n
  have lift (I : Multiset ℕ) (hi : ∀ x ∈ I, x ∈ B) : ∃ n, ∀ x ∈ I, x ∈ S n := by
    induction I using Multiset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | cons a I ih =>
      obtain ⟨i,ha⟩ := Set.mem_iUnion.mp (hi a (by simp))
      obtain ⟨j,hj⟩ := ih fun x hx ↦ hi x (by simp [hx])
      refine ⟨max i j,?_⟩
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact mono (le_max_left i j) ha
      · exact mono (le_max_right i j) (hj x hx)
  have far (n : ℕ) : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      n < a ∧ a < b ∧ b < c ∧ c < d ∧ b+c+h = a+d := by
    have incl : (nextS (seq n)).val.1 ⊆ B := by rw [← succ]; exact inc (n+1)
    obtain ⟨a,ha,b,hb,c,hc,d,hd,lt,rest⟩ := (hs (seq n)).2.2
    exact ⟨a,incl ha,b,incl hb,c,incl hc,d,incl hd,(grow.id_le n).trans_lt lt,rest⟩
  refine ⟨B,inc 0,?_,?_,?_,far⟩
  · intro I J hi hj
    obtain ⟨i,hI⟩ := lift I hi
    obtain ⟨j,hJ⟩ := lift J hj
    exact (seq (max i j)).property.1 I J (fun x hx ↦ mono (le_max_left i j) (hI x hx))
      (fun x hx ↦ mono (le_max_right i j) (hJ x hx))
  · intro fin
    obtain ⟨n,hn⟩ := fin.bddAbove
    obtain ⟨a,ha,_,_,_,_,_,_,lt,_⟩ := far n
    exact lt.not_ge (hn ha)
  · intro x hx y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    exact (seq (max i j)).property.2.2.2 x (mono (le_max_left i j) hi)
      y (mono (le_max_right i j) hj)

/-- The old gap 2-1 misses the recurring shift 2 by exactly one. -/
theorem unit_error_example :
    ∃ B : Set ℕ, {1,2} ⊆ B ∧ NtupleCondition B 3 ∧ B.Infinite ∧
      (∀ x ∈ B, ∀ y ∈ B, x+2 ≠ y) ∧
      ∀ n : ℕ, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        n < a ∧ a < b ∧ b < c ∧ c < d ∧ b+c+2 = a+d := by
  apply infinite_repeated_shift (M := 2)
  · intro I J hi hj ci cj he
    obtain ⟨x,y,z,hxy,hyz,rfl⟩ := ordered_triple ci
    obtain ⟨u,v,w,huv,hvw,rfl⟩ := ordered_triple cj
    simp at hi hj he
    rw [show x = u by omega, show y = v by omega, show z = w by omega]
  · simp
  · decide
  · decide
  · simp

#print axioms unit_error_example
#print axioms repeat_non_gap
#print axioms infinite_repeated_shift
end Erdos41
