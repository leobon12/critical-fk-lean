import CriticalFK.P209Half
import CriticalFK.P208Labels

noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- An enclosing disk selects the inner side of a loop contained in it.
The common exterior point removes the ambiguity between the two sides. -/
theorem inner_side_subset {W V : Wall} (hW : W.Valid) (hV : V.Valid)
    {s u : Side} (htr : V.loop.trace ⊆ W.side s)
    (hout : (W.side s.opp ∩ V.side u.opp).Nonempty) : V.side u ⊆ W.side s := by
  have hs := P209.sides hW s
  have hv := P209.sides hV u
  have hd : Disjoint (W.side s.opp ∪ W.loop.trace) V.loop.trace := by
    refine (disjoint_union_left.mpr ⟨hs.disj.symm, hs.disjA.symm⟩).mono_right htr
  obtain ⟨z, hzW, hzV⟩ := hout
  have H := P202.sub_side hV (P202.side_union_connected hW s.opp).isPreconnected
    hd ⟨z, Or.inl hzW, hzV⟩
  exact (P209.sub_iff hW hv.openA).mpr
    (hv.disj.mono_right (subset_union_left.trans H))

/-- Opposite sides reverse inclusion. -/
theorem opposite_side_antitone {W V : Wall} (hW : W.Valid) (hV : V.Valid)
    {s u : Side} (h : W.side s ⊆ V.side u) : V.side u.opp ⊆ W.side s.opp := by
  apply (P209.sub_iff hW (P209.sides hV u).openB).mpr
  rw [P209.opp_opp]
  exact ((P209.sides hV u).disj.mono_left h).symm

/-- At a first penetrating parent, every child hole that meets the inner
disk is contained in that disk. This is purely Jordan separation. -/
theorem penetrating_child_subset {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {W P V : Wall} (hW : W.Valid) {s t u : Side}
    (hP : EnclosingParent S (W.side s) P t)
    (hV : DirectChild S P t V) (hu : V.side u ⊆ P.side t)
    (hd : W.loop ≠ V.loop → Disjoint W.loop.trace V.loop.trace)
    (hmeet : (W.side s ∩ V.side u).Nonempty) : V.side u ⊆ W.side s := by
  have hPv := (hS.1 P hP.1).1
  have hVv := (hS.1 V hV.1).1
  have hw := P209.sides hW s
  have hv := P209.sides hVv u
  have hp := P209.sides hPv t
  have hWP : W.side s ⊆ P.side t :=
    (P209.sub_iff hPv hw.openA).mpr ((P209.closure_sub_iff hPv hw.openA).mp hP.2.1)
  have hn : ¬ W.side s ⊆ V.side u := fun h => hP.2.2 ⟨V, u, hV, h, hu⟩
  have htouch : (V.loop.trace ∩ W.side s).Nonempty := by
    by_contra h
    have hd' : Disjoint (W.side s) V.loop.trace := by
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact (disjoint_iff_inter_eq_empty.mpr h).symm
    exact hn (P202.sub_side hVv hw.connA.isPreconnected hd' hmeet)
  have hne : W.loop ≠ V.loop := by
    intro e
    obtain ⟨x, hxV, hxW⟩ := htouch
    exact hw.disjA.le_bot ⟨hxW, e ▸ hxV⟩
  have htr : V.loop.trace ⊆ W.side s :=
    P202.sub_side hW (P202.trace_connected hVv).isPreconnected (hd hne).symm htouch
  obtain ⟨z, hz⟩ := hp.connB.nonempty
  exact inner_side_subset hW hVv htr ⟨z,
    opposite_side_antitone hW hPv hWP hz, opposite_side_antitone hVv hPv hu hz⟩

/-- The penetrating loop lies in the parent's carpet. Open child holes
cannot contain a point of the loop without also meeting its inner side. -/
theorem penetrating_trace_subset_carpet {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {W P : Wall} (hW : W.Valid) {s t : Side}
    (hP : EnclosingParent S (W.side s) P t)
    (hd : ∀ V, Occurs S V → W.loop ≠ V.loop → Disjoint W.loop.trace V.loop.trace) :
    W.loop.trace ⊆ sideCarpet S P t := by
  have hw := P209.sides hW s
  intro z hz
  refine ⟨hP.2.1 (hw.clA hz), ?_⟩
  simp only [mem_iUnion, exists_prop]
  rintro ⟨V, hV, u, hu, hzV⟩
  have hVv := (hS.1 V hV.1).1
  obtain ⟨x, hxV, hxW⟩ := mem_closure_iff.mp (hw.clA hz) (V.side u)
    (P209.side_open hVv u) hzV
  have hs := penetrating_child_subset hS hW hP hV hu (hd V hV.1) ⟨x, hxW, hxV⟩
  exact hw.disjA.le_bot ⟨hs hzV, hz⟩

end CriticalFK.P208
