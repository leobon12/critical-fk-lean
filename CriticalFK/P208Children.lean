import CriticalFK.P208Penetration

noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- A nontrivial connected loop has no isolated point. In particular, a
closed set containing the loop off the coordinate pole contains it all. -/
theorem trace_subset_closed_of_off_point {W : Wall} (hW : W.Valid)
    {a : Sph} {K : Set Sph} (hK : IsClosed K) (h : W.loop.trace \ {a} ⊆ K) :
    W.loop.trace ⊆ K := by
  by_cases ha : a ∈ K
  · intro x hx
    by_cases hxa : x = a
    · exact hxa ▸ ha
    · exact h ⟨hx, hxa⟩
  · have he := isPreconnected_iff_subset_of_disjoint_closed.1
      (P202.trace_connected hW).isPreconnected {a} K isClosed_singleton hK
      (fun x hx => by
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr (h ⟨hx, hxa⟩)) (by
          rw [eq_empty_iff_forall_notMem]
          rintro x ⟨-, hxa, hxK⟩
          exact ha ((mem_singleton_iff.mp hxa) ▸ hxK))
    exact he.resolve_left (P209.simple_trace_nontrivial hW.1).not_subset_singleton

/-- Each direct-child hole is an actual connected component of the
complement of its parent's carpet. -/
theorem child_component {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P V : Wall} {t u : Side} (hP : Occurs S P) (hV : DirectChild S P t V)
    (hu : V.side u ⊆ P.side t) {x : Sph} (hx : x ∈ V.side u) :
    connectedComponentIn (P209.hol S P t) x = V.side u := by
  have hv := P209.sides (hS.1 V hV.1).1 u
  have hsub : V.side u ⊆ P209.hol S P t :=
    fun y hy => ⟨V, u, P209.inn_of_child hS hP hV hu, hy⟩
  refine Subset.antisymm ?_ (hv.connA.isPreconnected.subset_connectedComponentIn hx hsub)
  have hd := P209.child_off hS hP hV
  have hm : P209.hol S P t ⊆ V.loop.traceᶜ := fun y hy ht => hd.le_bot ⟨ht, hy⟩
  exact (connectedComponentIn_mono x hm).trans (hv.compA hx).subset

theorem sideCarpet_closed {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : Wall} {t : Side} (hP : Occurs S P) : IsClosed (sideCarpet S P t) := by
  rw [P209.sideCarpet_eq hS hP]
  exact isClosed_closure.sdiff (P209.hol_open hS)

/-- Equality of carpets away from one point still identifies every full
child boundary, since that boundary cannot have an isolated point. -/
theorem child_trace_subset_of_carpet_eq_off_point {p q : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T) {P Q V : Wall} {s t : Side}
    (hQ : Occurs T Q) (hV : DirectChild S P s V) {a : Sph}
    (he : sideCarpet S P s \ {a} = sideCarpet T Q t \ {a}) :
    V.loop.trace ⊆ sideCarpet T Q t := by
  apply trace_subset_closed_of_off_point (hS.1 V hV.1).1 (sideCarpet_closed hT hQ)
  intro x hx
  exact ((he ▸ (show x ∈ sideCarpet S P s \ {a} from
    ⟨P202.trace_sub_sideCarpet hS hV hx.1, hx.2⟩)) :
      x ∈ sideCarpet T Q t \ {a}).1

/-- A child's inside is uniquely recovered from the parent side and its
carpet. This also handles the deleted coordinate pole in the Palm rule. -/
theorem child_match_of_carpet_eq {p q : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T) {P Q V : Wall} {s t u : Side}
    (hP : Occurs S P) (hQ : Occurs T Q) (hV : DirectChild S P s V)
    (hu : V.side u ⊆ P.side s) (hs : P.side s = Q.side t)
    (he : sideCarpet S P s \ {pole} = sideCarpet T Q t \ {pole}) :
    ∃ X v, DirectChild T Q t X ∧ X.side v ⊆ Q.side t ∧
      V.loop = X.loop ∧ V.side u = X.side v := by
  have hVv := (hS.1 V hV.1).1
  have hv := P209.sides hVv u
  obtain ⟨n, hn⟩ := P209.exists_rp hv.openA hv.connA.nonempty
  have hnp : P209.rp n ≠ pole := OnePoint.coe_ne_infty _
  have hni : P209.rp n ∈ P209.hol S P s :=
    ⟨V, u, P209.inn_of_child hS hP hV hu, hn⟩
  have hnt : P209.rp n ∈ P209.hol T Q t := by
    by_contra h
    have hc : P209.rp n ∈ sideCarpet T Q t \ {pole} := by
      rw [P209.sideCarpet_eq hT hQ]
      exact ⟨⟨subset_closure (hs ▸ hu hn), h⟩, hnp⟩
    rw [← he, P209.sideCarpet_eq hS hP] at hc
    exact hc.1.2 hni
  obtain ⟨Y, w, hY, hnY⟩ := hnt
  obtain ⟨X, v, hX, hXc, hYX⟩ := P209.exists_child hT hQ hY
  have hx := P209.sides (hT.1 X hX.1).1 v
  have hdV : Disjoint V.loop.trace (X.side v) := by
    have h1 := child_trace_subset_of_carpet_eq_off_point hS hT hQ hV he
    rw [P209.sideCarpet_eq hT hQ] at h1
    exact disjoint_left.mpr fun z hz hzx => (h1 hz).2 ⟨X, v, hX, hzx⟩
  have hdX : Disjoint X.loop.trace (V.side u) := by
    have h1 := child_trace_subset_of_carpet_eq_off_point hT hS hP hXc he.symm
    rw [P209.sideCarpet_eq hS hP] at h1
    exact disjoint_left.mpr fun z hz hzv =>
      (h1 hz).2 ⟨V, u, P209.inn_of_child hS hP hV hu, hzv⟩
  have hsub : V.side u ⊆ X.side v :=
    P202.sub_side (hT.1 X hX.1).1 hv.connA.isPreconnected hdX.symm
      ⟨P209.rp n, hn, hYX hnY⟩
  have hsup : X.side v ⊆ V.side u :=
    P202.sub_side hVv hx.connA.isPreconnected hdV.symm
      ⟨P209.rp n, hYX hnY, hn⟩
  have hside := hsub.antisymm hsup
  refine ⟨X, v, hXc, hX.2.2, ?_, hside⟩
  apply P209.loop_eq_of_trace_eq hVv.1 (hT.1 X hX.1).1.1
  rw [← hv.frontierA, ← hx.frontierA, hside]

end CriticalFK.P208
