import CriticalFK.P2006Lists
import CriticalFK.P227TwinRead

/-! P2006: **a caller inside O₁ has the same routes in both copies** (`Inner`): same node, same source and targets, and P6.13 for the two paths to one target. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2006
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553

theorem slot_left {D E : Data} {n : ℕ} (h : P227.Slot K13.depth (K13.alone D.1) 0 n) : P227.Slot K13.depth (two D E) 0 n := ⟨h.pres,⟨⟨h.all.ok.valid,h.all.ok.disc,h.all.ok.rim,h.all.ok.most,h.all.ok.off⟩,h.all.region,h.all.lay⟩,h.pull⟩
theorem slot_right {D E : Data} {m : ℕ} (h : P227.Slot K13.depth (K13.alone E.1) 0 m) : P227.Slot K13.depth (two D E) 1 m := ⟨h.pres,⟨⟨h.all.ok.valid,h.all.ok.disc,h.all.ok.rim,h.all.ok.most,h.all.ok.off⟩,h.all.region,h.all.lay⟩,h.pull⟩

/-- The field of a caller is a part of a field of the plane. -/
theorem field_part (D : Data) (n : ℕ) : ∃ h : PlaneField, (K13.caller D.1 n).node.field = restrictField (K13.caller D.1 n).node.domain h := by
  refine ⟨S10.liftAtWall D.1.1.1 (S10.selectedWall (S11.comparisonWalls D.1.1.1) (S11.callerIndex n).1),?_⟩
  exact (P214.sweepNode_field_eq_restrict _ _ _ _).trans (MoT.S03S2.rest_rest (P214.sweepNode_domain_subset_root _ _ _ _) le_top _)

theorem same_field {C C' : S11.UnroutedCaller} (h : P1896.Twin C C') (hf : ∃ h : PlaneField, C.node.field = restrictField C.node.domain h) : P231.SameField C C' := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨h1,-,-⟩ := h
  refine ⟨g,g,hg,?_,rfl⟩
  rw [← h1]; exact hg

theorem inner {O₁ O₂ : Window} {D E : Data} (hO : P598.Inside O₁ O₂) (sD : ∀ n, K13.Met D.1 n → P227.Slot K13.depth (K13.alone D.1) 0 n)
    (sE : ∀ n, K13.Met E.1 n → P227.Slot K13.depth (K13.alone E.1) 0 n) (hP : Matched D E) (hT : Twins O₁ D E) (hK : P598.SameLocal O₁ O₂ D.1 E.1) :
    Inner O₁ D E := by
  intro n hn hi
  obtain ⟨m,hm,ht⟩ := hT n hn.1 hi
  obtain ⟨e1,e2⟩ := hK.2.2.1 n m hn.1.1 hm.1 (hi.trans (subset_closure.trans hO.2)) ht.same
  have T : P227.Twin K13.depth (two D E) O₁ 0 n 1 m := ⟨slot_left (sD n hn.1),slot_right (sE m hm),hi,ht.same,same_field ht (field_part D n),e1,e2⟩
  have hb : IsCompact (closure (points (S11.slotCaller K13.depth (two D E).1 0 n).node.domain)) :=
    hO.1.of_isClosed_subset isClosed_closure (hi.trans subset_closure)
  have key : ∀ j, S11.fanPortion K13.depth (K13.alone D.1) 0 n (aim D n j) = S11.fanPortion K13.depth (K13.alone E.1) 0 m (aim E m j) := fun j => by
    have a1 := P227.slot_test T.l.all.ok j
    have a2 := P227.slot_test T.r.all.ok j
    rw [← T.tgt j] at a2
    have hM : P227.Mt K13.depth (two D E) O₁ 0 n 1 m (S11.targetPoint (two D E) 0 n j) (S11.targetPoint (two D E) 0 n j) := by
      have := hP O₁ n m j j hn.1 hm T.sm
      rw [show aim E m j = aim D n j from (e2 j).symm] at this
      exact this
    have := T.path hM a1 a2 (P227.path_off_pole T.l.all (P227.region_bounded T.l.all hb).2 a1) (P227.path_off_pole T.r.all (P227.region_bounded T.r.all (T.dom ▸ hb)).2 a2)
    rw [show aim E m j = aim D n j from (e2 j).symm]
    exact this
  refine ⟨m,⟨hm,?_⟩,ht,fun j => ⟨e2 j,fun x y => ?_⟩⟩
  · rw [← ht.node]; exact hn.2
  · have h1 := key j
    unfold aim at h1
    unfold FanBefore
    simp only [h1]

end CriticalFK.P2006
#print axioms CriticalFK.P2006.inner
