import CriticalFK.P208PlanCore
import CriticalFK.P209Enc

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P208
open S10 P202

/-- A cut carpet identifies a whole child boundary, even though the
enclosing parents of the two carpets need not coincide. -/
theorem child_match_of_cut_carpet {p q : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T) {W P V : Wall} {s t u : Side}
    (hW : Occurs S W) (hP : EnclosingParent T (W.side s) P t)
    (hV : DirectChild S W s V) (hu : V.side u ⊆ W.side s)
    (hd : ∀ X, Occurs T X → W.loop ≠ X.loop → Disjoint W.loop.trace X.loop.trace)
    (he : (closure (W.side s) ∩ (sideCarpet T P t ∪ W.loop.trace)) \ {pole} =
      sideCarpet S W s \ {pole}) :
    ∃ X v, DirectChild T P t X ∧ X.side v ⊆ P.side t ∧
      V.loop = X.loop ∧ V.side u = X.side v := by
  have hWv := valid_of hS hW
  have hVv := valid_of hS hV.1
  have hPv := valid_of hT hP.1
  have hv := P209.sides hVv u
  have henc := (P209.enc_iff hT hWv hP.1).1 hP
  have hWP := P209.enc_sub hT hWv hP.1 henc
  have htrV : V.loop.trace ⊆ sideCarpet T P t := by
    apply trace_subset_closed_of_off_point hVv (sideCarpet_closed hT hP.1)
    intro z hz
    have hzS : z ∈ sideCarpet S W s \ {pole} :=
      ⟨trace_sub_sideCarpet hS hV hz.1, hz.2⟩
    rw [← he] at hzS
    exact hzS.1.2.resolve_right fun hzW =>
      (side_disj hWv s).le_bot ⟨hV.2.1 hz.1, hzW⟩
  obtain ⟨n, hn⟩ := P209.exists_rp hv.openA hv.connA.nonempty
  have hnp : P209.rp n ≠ pole := OnePoint.coe_ne_infty _
  have hni : P209.rp n ∈ P209.hol S W s :=
    ⟨V, u, P209.inn_of_child hS hW hV hu, hn⟩
  have hnt : P209.rp n ∈ P209.hol T P t := by
    by_contra h
    have hc : P209.rp n ∈ sideCarpet T P t := by
      rw [P209.sideCarpet_eq hT hP.1]
      exact ⟨subset_closure (hWP (hu hn)), h⟩
    have hh : P209.rp n ∈ sideCarpet S W s \ {pole} :=
      he ▸ ⟨⟨subset_closure (hu hn), Or.inl hc⟩, hnp⟩
    rw [P209.sideCarpet_eq hS hW] at hh
    exact hh.1.2 hni
  obtain ⟨Y, w, hY, hnY⟩ := hnt
  obtain ⟨X, v, hX, hXc, hYX⟩ := P209.exists_child hT hP.1 hY
  have hXv := valid_of hT hX.1
  have hx := P209.sides hXv v
  have hXW : X.side v ⊆ W.side s :=
    penetrating_child_subset hT hWv hP hXc hX.2.2 (hd X hX.1)
      ⟨P209.rp n, hu hn, hYX hnY⟩
  have htrX : X.loop.trace ⊆ sideCarpet S W s := by
    apply trace_subset_closed_of_off_point hXv (sideCarpet_closed hS hW)
    intro z hz
    have hh : z ∈ sideCarpet S W s \ {pole} := he ▸
      ⟨⟨closure_mono hXW (hx.clA hz.1),
        Or.inl (trace_sub_sideCarpet hT hXc hz.1)⟩, hz.2⟩
    exact hh.1
  have hdV : Disjoint V.loop.trace (X.side v) := by
    rw [P209.sideCarpet_eq hT hP.1] at htrV
    exact disjoint_left.mpr fun z hz hzx => (htrV hz).2 ⟨X, v, hX, hzx⟩
  have hdX : Disjoint X.loop.trace (V.side u) := by
    rw [P209.sideCarpet_eq hS hW] at htrX
    exact disjoint_left.mpr fun z hz hzv =>
      (htrX hz).2 ⟨V, u, P209.inn_of_child hS hW hV hu, hzv⟩
  have hsub : V.side u ⊆ X.side v :=
    sub_side hXv hv.connA.isPreconnected hdX.symm ⟨P209.rp n, hn, hYX hnY⟩
  have hsup : X.side v ⊆ V.side u :=
    sub_side hVv hx.connA.isPreconnected hdV.symm ⟨P209.rp n, hYX hnY, hn⟩
  have hside := hsub.antisymm hsup
  refine ⟨X, v, hXc, hX.2.2, ?_, hside⟩
  apply P209.loop_eq_of_trace_eq hVv.1 hXv.1
  rw [← hv.frontierA, ← hx.frontierA, hside]

#print axioms child_match_of_cut_carpet
end CriticalFK.P208
