import CriticalFK.P1082Plan

/-! P1124: an immediate addressed child in a side tree is a physical DirectChild. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1124
open S10 P801

/-- The two sides of a wall whose trace lies in one side of `W` cannot both lie there. -/
theorem side_unique {W Y : S10.Wall} (hW : W.Valid) (hY : Y.Valid) {s q r : Side}
    (ht : Y.loop.trace ⊆ W.side s) (hq : Y.side q ⊆ W.side s)
    (hr : Y.side r ⊆ W.side s) : q = r := by
  by_contra hne
  have hall : ∀ x, x ∈ W.side s := by
    intro x
    by_cases hx : x ∈ Y.loop.trace
    · exact ht hx
    · have hu : x ∈ Y.left ∪ Y.right := by
        rw [(P209.wall_sides hY).union]; exact hx
      cases q <;> cases r
      · exact (hne rfl).elim
      · exact hu.elim (fun h => hq h) (fun h => hr h)
      · exact hu.elim (fun h => hr h) (fun h => hq h)
      · exact (hne rfl).elim
  obtain ⟨x, hx⟩ := (P202.trace_connected hW).nonempty
  exact (P209.sides hW s).disjA.le_bot ⟨hall x, hx⟩

theorem Gap2_of : CriticalFK.P1082.Gap2 := by
  intro p h S hv W s D hW hD a i hi V X t u hV hX hVa hXi
  have ha := D.tree.parent_active i a hi
  have hWv := (hv.1 W hW).1
  have hVs := P209.sides (hv.1 V hV).1 t
  have hXs := P209.sides (hv.1 X hX).1 u
  have hXt : X.loop.trace ⊆ closure (D.tree.domain (i :: a)) := by
    rw [← hXi]; exact hXs.clA
  have hroot : D.tree.domain a ⊆ W.side s := by
    rw [← hD.1]
    simpa only [List.append_nil] using D.tree.domain_suffix a [] (by simpa using ha)
  refine ⟨hX, hVa ▸ hXt.trans (D.tree.child_closure i a hi), ?_⟩
  rintro ⟨Y, hY, hYX, hYV, r, hXY, hYr⟩
  have hYv := (hv.1 Y hY).1
  have hYW : Y.loop.trace ⊆ W.side s := (hVa ▸ hYV).trans hroot
  obtain ⟨b, q, -, hb, hYb⟩ := hD.2.2.2 Y hY hYW
  have hqr : q = r := by
    refine side_unique hWv hYv hYW ?_ ((hVa ▸ hYr).trans hroot)
    rw [hYb, ← hD.1]
    simpa only [List.append_nil] using D.tree.domain_suffix b [] (by simpa using hb)
  subst q
  have hYs := P209.sides hYv r
  obtain ⟨x, hx⟩ := (P202.trace_connected (hv.1 X hX).1).nonempty
  obtain ⟨y, hy⟩ := (P202.trace_connected hYv).nonempty
  obtain ⟨z, hzb, hzi⟩ := mem_closure_iff.1 (hXt hx) _ (D.tree.isOpen b) (hYb ▸ hXY hx)
  rcases P1082.overlap_suffix D.tree hb hi hzb hzi with ⟨c, hc⟩ | ⟨c, hc⟩
  · cases c with
    | nil =>
      apply hYX
      apply P209.loop_eq_of_trace_eq hYv.1 (hv.1 X hX).1.1
      rw [← hYs.frontierA, ← hXs.frontierA, hYb, hXi]
      exact congrArg (fun e => frontier (D.tree.domain e)) hc
    | cons j c =>
      have hca : c ++ b = a := (List.cons.inj hc).2
      have hab : V.side t ⊆ Y.side r := by
        rw [hVa, hYb, ← hca]
        exact D.tree.domain_suffix c b (hca.symm ▸ ha)
      exact hYs.disjA.le_bot ⟨hab (hYV hy), hy⟩
  · have hbi : Y.side r ⊆ X.side u := by
      rw [hYb, hXi, ← hc]
      exact D.tree.domain_suffix c (i :: a) (hc.symm ▸ hb)
    exact hXs.disjA.le_bot ⟨hbi (hXY hx), hx⟩

end CriticalFK.P1124
