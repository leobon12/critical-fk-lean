import CriticalFK.P209Loops
import CriticalFK.P209PickEx
import CriticalFK.P1761Sides
import CriticalFK.P556Walls

/-! P1855: **sides of loops which do not meet the central loop.** `Flank S Rt R n s`: R is the side s of the loop number n of S, and the central
loop Rt does not come into R. Such sides are nested or disjoint, and name their loop. No probability. -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1855
open S10 P209

/-- R is the side s of the loop number n, and Rt does not meet it. -/
def Flank (S : WallSystem) (Rt R : Set Sph) (n : ℕ) (s : Side) : Prop := ∃ W, S n = some W ∧ W.side s = R ∧ Disjoint Rt R

/-- Loops of a sample, with the central one among them. -/
structure Rooted (S : WallSystem) (Rt : Set Sph) : Prop where
  valid : ValidSystem false S
  root : ∃ m W, S m = some W ∧ W.loop.trace = Rt

variable {S S' : WallSystem} {Rt Rt' R Q R' : Set Sph} {n m n' : ℕ} {s t s' : Side}

theorem Side.flip_ne {s t : Side} (h : s ≠ t) : (s = .left ∧ t = .right) ∨ (s = .right ∧ t = .left) := by
  cases s <;> cases t <;> simp_all

theorem side_two {W : Wall} (h : W.Valid) (s : Side) : ∃ B, TwoSides W.loop.trace (W.side s) B ∧ ∀ t, t ≠ s → W.side t = B := by
  cases s
  · exact ⟨W.right,wall_sides h,fun t ht => by cases t <;> [exact absurd rfl ht; rfl]⟩
  · exact ⟨W.left,(wall_sides h).symm,fun t ht => by cases t <;> [rfl; exact absurd rfl ht]⟩

theorem Rooted.wall (h : Rooted S Rt) {W : Wall} (hW : S n = some W) : W.Valid := (h.valid.1 W ⟨n,hW⟩).1

theorem Rooted.nonempty (h : Rooted S Rt) : Rt.Nonempty := by
  obtain ⟨m,W,h1,h2⟩ := h.root
  rw [← h2]; exact (simple_trace_nontrivial (h.wall h1).1).nonempty

/-- Two loops with a common point are one. -/
theorem Rooted.meet (h : Rooted S Rt) {W V : Wall} (hW : S n = some W) (hV : S m = some V) {z : Sph} (h1 : z ∈ W.loop.trace) (h2 : z ∈ V.loop.trace) :
    n = m := by
  by_contra hn
  exact disjoint_left.1 (h.valid.2.2.2 W V ⟨n,hW⟩ ⟨m,hV⟩ fun e => hn (h.valid.2.1 n m W V hW hV e)) h1 h2

/-- A connected set which misses a loop and meets one side lies in it. -/
theorem within {T A B C : Set Sph} (h : TwoSides T A B) (hC : IsPreconnected C) (h1 : Disjoint C T) (h2 : (C ∩ A).Nonempty) : C ⊆ A :=
  hC.subset_left_of_subset_union h.openA h.openB h.disj (by rw [h.union]; exact subset_compl_iff_disjoint_right.2 h1) h2

theorem Flank.two (hS : Rooted S Rt) (h : Flank S Rt R n s) : ∃ W B, S n = some W ∧ TwoSides W.loop.trace R B ∧ ∀ t, t ≠ s → W.side t = B := by
  obtain ⟨W,h1,rfl,-⟩ := h
  obtain ⟨B,h2,h3⟩ := side_two (hS.wall h1) s
  exact ⟨W,B,h1,h2,h3⟩

theorem trace_of {T A B : Set Sph} (h : TwoSides T A B) : closure A \ A = T := by
  rw [h.closureA, union_sdiff_left, sdiff_eq_left]; exact h.disjA.symm

/-- **A side names its loop.** -/
theorem Flank.unique (hS : Rooted S Rt) (h : Flank S Rt R n s) (h' : Flank S Rt R n' s') : n = n' ∧ s = s' := by
  obtain ⟨W,B,h1,h2,h3⟩ := h.two hS
  obtain ⟨V,C,g1,g2,-⟩ := h'.two hS
  have e : W.loop.trace = V.loop.trace := (trace_of h2).symm.trans (trace_of g2)
  obtain ⟨z,hz⟩ := (simple_trace_nontrivial (hS.wall h1).1).nonempty
  have hn := hS.meet h1 g1 hz (e ▸ hz)
  subst hn
  refine ⟨rfl,by_contra fun hs => ?_⟩
  obtain ⟨V',k1,k2,-⟩ := h'
  obtain rfl : W = V' := Option.some.inj (h1.symm.trans k1)
  have h4 := h3 s' (Ne.symm hs)
  rw [k2] at h4
  obtain ⟨y,hy⟩ := h2.connA.nonempty
  exact disjoint_left.1 h2.disj hy (h4 ▸ hy)

/-- Only one side of a loop which is a proper part of another side misses the central loop. -/
theorem Flank.strict (hS : Rooted S Rt) (h : Flank S Rt R n s) (h' : Flank S Rt R' n s') (hQ : Flank S Rt Q m t) (hR : R ⊂ Q) : s' = s := by
  obtain ⟨W,B,h1,h2,h3⟩ := h.two hS
  by_contra hs
  obtain ⟨V',k1,k2,k3⟩ := h'
  obtain rfl : W = V' := Option.some.inj (h1.symm.trans k1)
  rw [h3 s' hs] at k2
  subst k2
  obtain ⟨V,C,g1,g2,-⟩ := hQ.two hS
  have h5 : ¬Disjoint Q W.loop.trace := fun hd => by
    obtain ⟨y,hy⟩ := h2.connA.nonempty
    exact hR.2 (within h2 g2.connA.isPreconnected hd ⟨y,hR.1 hy,hy⟩)
  obtain ⟨y,hy1,hy2⟩ := not_disjoint_iff.1 h5
  obtain ⟨r,X,r1,r2⟩ := hS.root
  obtain ⟨z,hz⟩ := hS.nonempty
  have h6 : z ∉ W.loop.trace := fun hz' => by
    have := hS.meet h1 r1 hz' (r2.symm ▸ hz)
    subst this
    obtain rfl : W = X := Option.some.inj (h1.symm.trans r1)
    obtain ⟨-,-,-,hd⟩ := hQ
    exact disjoint_left.1 hd (r2 ▸ hy2) hy1
  rcases (h2.union.symm ▸ h6 : z ∈ R ∪ B) with h7 | h7
  · obtain ⟨-,-,-,hd⟩ := h
    exact disjoint_left.1 hd hz h7
  · exact disjoint_left.1 k3 hz h7

/-- **Sides which meet are nested.** -/
theorem Flank.nested (hS : Rooted S Rt) (h : Flank S Rt R n s) (hQ : Flank S Rt Q m t) (hm : (R ∩ Q).Nonempty) : R ⊆ Q ∨ Q ⊆ R := by
  obtain ⟨W,B,h1,h2,h3⟩ := h.two hS
  obtain ⟨V,C,g1,g2,g3⟩ := hQ.two hS
  by_cases hnm : n = m
  · subst hnm
    obtain rfl : W = V := Option.some.inj (h1.symm.trans g1)
    exact .inl (within g2 h2.connA.isPreconnected h2.disjA hm)
  have hd : Disjoint W.loop.trace V.loop.trace := disjoint_left.2 fun z z1 z2 => hnm (hS.meet h1 g1 z1 z2)
  have cW := isPreconnected_trace W.loop
  have cV := isPreconnected_trace V.loop
  obtain ⟨y,hy⟩ := (simple_trace_nontrivial (hS.wall g1).1).nonempty
  rcases (h2.union.symm ▸ (disjoint_right.1 hd hy) : y ∈ R ∪ B) with h5 | h5
  swap
  · have h6 := within h2.symm cV hd.symm ⟨y,hy,h5⟩
    exact .inl (within g2 h2.connA.isPreconnected (h2.disj.mono_right h6) hm)
  obtain ⟨w,hw⟩ := (simple_trace_nontrivial (hS.wall h1).1).nonempty
  rcases (g2.union.symm ▸ (disjoint_left.1 hd hw) : w ∈ Q ∪ C) with k5 | k5
  swap
  · have h6 := within g2.symm cW hd ⟨w,hw,k5⟩
    exact .inr (within h2 g2.connA.isPreconnected (g2.disj.mono_right h6) (inter_comm R Q ▸ hm))
  exfalso
  have h6 := within h2 cV hd.symm ⟨y,hy,h5⟩
  have h7 := within g2 cW hd ⟨w,hw,k5⟩
  obtain ⟨u,hu,huB⟩ := mem_closure_iff.1 (h2.clB hw) Q g2.openA k5
  have h8 : B ⊆ Q := within g2 h2.connB.isPreconnected (h2.disj.symm.mono_right h6) ⟨u,huB,hu⟩
  obtain ⟨z,hz⟩ := hS.nonempty
  have a1 : z ∉ R := fun h' => by obtain ⟨-,-,-,hd⟩ := h; exact disjoint_left.1 hd hz h'
  have a2 : z ∉ Q := fun h' => by obtain ⟨-,-,-,hd⟩ := hQ; exact disjoint_left.1 hd hz h'
  have a3 : z ∉ W.loop.trace := fun h' => a2 (h7 h')
  rcases (h2.union.symm ▸ a3 : z ∈ R ∪ B) with h9 | h9
  · exact a1 h9
  · exact a2 (h8 h9)

theorem Flank.regular (hS : Rooted S Rt) (h : Flank S Rt R n s) : interior (closure R) = R := by
  obtain ⟨W,B,-,h2,-⟩ := h.two hS
  exact Subset.antisymm (P1761.interior_side h2) (interior_maximal subset_closure h2.openA)

theorem Flank.ne (hS : Rooted S Rt) (h : Flank S Rt R n s) : R.Nonempty := by
  obtain ⟨W,B,-,h2,-⟩ := h.two hS
  exact h2.connA.nonempty

/-- **Loops inside a window are seen there.** -/
theorem Flank.transfer (hS : Rooted S Rt) (hS' : Rooted S' Rt') {U : Window} (hl : SameLocalWalls (onSphere U) S S') (h : Flank S Rt R n s)
    (hU : closure R ⊆ onSphere U) (hd : Disjoint Rt' R) : ∃ n', Flank S' Rt' R n' s := by
  obtain ⟨W,B,h1,h2,-⟩ := h.two hS
  obtain ⟨V',k1,k2,-⟩ := h
  obtain rfl : W = V' := Option.some.inj (h1.symm.trans k1)
  obtain ⟨V,⟨n',hV⟩,hs⟩ := (loopsFromPortions false U _ _ hS.valid hS'.valid hl).1 W ⟨n,h1⟩ (h2.clA.trans hU)
  exact ⟨n',V,hV,(P556.sameWall_sides hs s).symm.trans k2,hd⟩

end CriticalFK.P1855
#print axioms CriticalFK.P1855.Flank.nested
#print axioms CriticalFK.P1855.Flank.transfer
