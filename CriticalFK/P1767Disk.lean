import CriticalFK.P1767Pos
import CriticalFK.P1767Big
import CriticalFK.P1767Exist

/-! P1767: a side of a loop, off the central one, is a disk of the tree for almost every input over the cast (`ex_disk`); and the geometry of a central
loop far away (`far_side`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1832 S10 P1855 P1586

variable {T : Kernel (Cast × Coins) Base} [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) {g : Sphered × Data → Input} {S : Set Tour}

/-- Every loop of J but the central one is the rim of a disk of v. -/
def Rims (X : Cast) (v : Input) : Prop := v.2.1 = X.1 ∧ ∀ W, Occurs (walls false X.2.1) W → W.loop.trace ≠ centre X.1 →
  ∃ a t, P1761.Positive v a ∧ coreCode v a = P1761.codeOf (closure (W.side t))

/-- Codes of all sides off the central loop. -/
def allCodes (X : Cast) : Set P1761.Code := {c | ∃ Q m t, Side0 X Q m t ∧ c = P1761.codeOf (closure Q)}

theorem allCodes_countable (X : Cast) : (allCodes X).Countable := by
  let Cs : Set P1761.Code := ⋃ (m : ℕ) (t : Side), {c | ∃ Q, Side0 X Q m t ∧ P1761.codeOf (closure Q) = c}
  have hCs : Cs.Countable := by
    refine countable_iUnion fun m => ?_
    refine countable_iUnion fun t => Subsingleton.countable ?_
    rintro _ ⟨Q,⟨W,a1,a2,-⟩,rfl⟩ _ ⟨Q',⟨V,b1,b2,-⟩,rfl⟩
    obtain rfl : W = V := Option.some.inj (a1.symm.trans b1)
    rw [← a2, ← b2]
  exact hCs.mono fun c ⟨Q,m,t,h1,h4⟩ => mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨t,(⟨Q,h1,h4.symm⟩ : ∃ Q, Side0 X Q m t ∧ P1761.codeOf (closure Q) = c)⟩⟩

theorem sides_ae (hg : Measurable g) (hS : GoodSet S) {X : Cast} (hX : GoodCast T (N := N) g S X) :
    ∀ᵐ v ∂inputK T hN g X, ∀ a, P1761.Positive v a → coreCode v a ∈ allCodes X := by
  refine ae_all_iff.2 fun a => ?_
  have hB : MeasurableSet {v : Input | P1761.Positive v a → coreCode v a ∈ allCodes X} := by
    have e : {v : Input | P1761.Positive v a → coreCode v a ∈ allCodes X} = {v | P1761.Positive v a}ᶜ ∪ {v | coreCode v a ∈ allCodes X} := by
      ext v; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (positive_measurable a).compl.union ((code_measurable a) (allCodes_countable X).measurableSet)
  refine inputK_ae hN hg hX hB fun e d s hd hs hu ⟨k0,k1,p,hp,h3,_,_⟩ => ?_
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical _ hs)
  obtain ⟨⟨p',hp',sp⟩,hc,-⟩ := tV a
  obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
  have k2 : (V a).positive = true := (congrArg Prod.fst sp.sign).symm.trans h3
  obtain ⟨-,-,-,l1,l2,l3⟩ := positive_fresh hV k0 k1 k2
  have hreg : ∀ k, region (tourAt g (X.1,d) s) k = region (bare (X.1,d)) k := fun k => rfl
  obtain ⟨n,t,hQ⟩ := (hd.sides _).1 ⟨(V a).caller,l1.1.1,l2,rfl⟩
  refine ⟨_,n,t,hQ,?_⟩
  rw [← hreg, ← l3]
  funext i
  change decide (K13.core _ a ∩ _).Nonempty = _
  rw [hc]; rfl

theorem rooted_of {X : Cast} (hX : GoodCast T (N := N) g S X) : Rooted (wallsOf X) (centre X.1) := by
  obtain ⟨e,he⟩ := hX.exists; obtain ⟨d,hd⟩ := he.exists; exact hd.1.rooted

/-- **A side off the central loop is a disk of the tree.** -/
theorem ex_disk (hg : Measurable g) (hS : GoodSet S) {X : Cast} (hX : GoodCast T (N := N) g S X) (hR : ∀ᵐ v ∂inputK T hN g X, Rims X v)
    {K : Set ℂ} {U : Window} {Q : Set Sph} {m : ℕ} {t : Side} (hQ : Side0 X Q m t) (hc : Disjoint (closure Q) (centre X.1)) (hU : closure Q ⊆ onSphere U)
    (hK : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, pt '' Metric.closedBall y δ ⊆ closure Q) :
    ∀ᵐ v ∂inputK T hN g X, ∃ a, P1432.DiskAround K U v a ∧ coreCode v a = P1761.codeOf (closure Q) := by
  have rX := rooted_of hX
  obtain ⟨W,B,h1,h2,h3⟩ := hQ.two rX
  obtain ⟨W',k1,k2,k3⟩ := id hQ
  obtain rfl : W = W' := Option.some.inj (h1.symm.trans k1)
  have hne : W.loop.trace ≠ centre X.1 := fun h => by
    obtain ⟨z,hz⟩ := (P209.simple_trace_nontrivial (rX.wall h1).1).nonempty
    exact disjoint_left.1 hc (h2.clA hz) (h ▸ hz)
  filter_upwards [hR, sides_ae hN hg hS hX] with v ⟨_,b1⟩ b2
  obtain ⟨a,t',b3,b4⟩ := b1 W ⟨m,h1⟩ hne
  obtain ⟨Q',m',s',b5,b6⟩ := b2 a b3
  have e1 : closure (W.side t') = closure Q' := code_inj isClosed_closure isClosed_closure (b4.symm.trans b6)
  have e2 : W.side t' = Q' := by
    obtain ⟨B',c1,-⟩ := side_two (rX.wall h1) t'
    have := Subset.antisymm (P1761.interior_side c1) (interior_maximal subset_closure c1.openA)
    rw [← this, e1, b5.regular rX]
  have e3 : t' = t := by
    by_contra hn
    have e4 := h3 t' hn
    obtain ⟨-,-,-,b7⟩ := b5
    obtain ⟨z,hz⟩ := rX.nonempty
    obtain ⟨n0,W0,w1,w2⟩ := rX.root
    have z1 : z ∉ Q := disjoint_left.1 k3 hz
    have z2 : z ∉ B := by rw [← e4, e2]; exact disjoint_left.1 b7 hz
    have z3 : z ∈ W.loop.trace := by
      by_contra hz'
      exact (h2.union.symm ▸ hz' : z ∈ Q ∪ B).elim z1 z2
    exact disjoint_left.1 hc (h2.clA z3) hz
  rw [e3, k2] at b4
  have hcore : P598.core .marks v a = closure Q := code_inj (core_closed _ _ _) isClosed_closure b4
  obtain ⟨p1,p2,p,p3,p4,p5,p6⟩ := b3
  exact ⟨a,⟨p1,p2,p,p3,p4,p5,p6,by rw [hcore]; exact hU,by rw [hcore]; exact hK⟩,b4⟩

/-- A central loop around a ball which contains Q does not come near Q, and no root side is part of Q. -/
theorem far_side {J : AuxiliaryField} {n : ℕ} {u : Sphered} (h : Around J n (centre u)) {Q : Set Sph} (hQ : closure Q ⊆ pt '' Metric.closedBall (0:ℂ) n)
    (h0 : (rootSide u true).Nonempty) : Disjoint (closure Q) (centre u) ∧ ¬rootSide u true ⊆ Q := by
  obtain ⟨V,s,-,hV,hT,-,hb⟩ := h
  obtain ⟨B,h1,-⟩ := side_two hV s
  rw [hT] at h1
  have hQA := hQ.trans hb
  refine ⟨h1.disjA.mono_left hQA,fun hR => ?_⟩
  have hAc : V.side s ⊆ (centre u)ᶜ := by rw [← h1.union]; exact subset_union_left
  have key : V.side s ⊆ rootSide u true := by
    obtain ⟨z,hz⟩ := h0
    have hzA : z ∈ V.side s := hQA (subset_closure (hR hz))
    have hcz := h1.connA.isPreconnected.subset_connectedComponentIn hzA hAc
    unfold rootSide at hz ⊢
    split_ifs at hz ⊢ with hm
    · rw [connectedComponentIn_eq hz]; exact hcz
    · intro w hw
      refine ⟨hAc hw,fun hw' => hz.2 ?_⟩
      rw [connectedComponentIn_eq hw']
      exact h1.connA.isPreconnected.subset_connectedComponentIn hw hAc hzA
  obtain ⟨w,hw⟩ : (centre u).Nonempty := by rw [← hT]; exact (P209.simple_trace_nontrivial hV.1).nonempty
  have h2 : w ∈ closure Q := closure_mono (key.trans hR) (h1.clA hw)
  exact disjoint_left.1 h1.disjA (hQA h2) hw

theorem root_nonempty {X : Cast} (hX : GoodCast T (N := N) g S X) : (rootSide X.1 true).Nonempty := by
  obtain ⟨e,he⟩ := hX.exists; obtain ⟨d,hd⟩ := he.exists
  have h := hd.1.root true
  obtain ⟨n,s,h1⟩ := (hd.1.sides _).1 ⟨_,h.1,h.2.1,h.2.2⟩
  exact h1.ne hd.1.rooted

/-- A closed set in the plane lies in a ball. -/
theorem in_ball {A : Set Sph} (hA : IsClosed A) {U : Window} (h : A ⊆ onSphere U) : ∃ n : ℕ, A ⊆ pt '' Metric.closedBall (0:ℂ) n := by
  have hc : IsCompact ((OnePoint.some : ℂ → Sph) ⁻¹' A) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hA.isCompact fun z hz => ?_
    obtain ⟨w,-,hw⟩ := h hz; exact ⟨w,hw⟩
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_ge R
  refine ⟨n,fun z hz => ?_⟩
  obtain ⟨w,-,rfl⟩ := h hz
  exact ⟨w,Metric.closedBall_subset_closedBall hn (hR hz),rfl⟩

end CriticalFK.P1767
#print axioms CriticalFK.P1767.ex_disk
#print axioms CriticalFK.P1767.far_side
#print axioms CriticalFK.P1767.in_ball
#print axioms CriticalFK.P1767.root_nonempty
