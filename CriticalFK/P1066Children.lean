import CriticalFK.P1082Plan

/-! Immediate addressed children of a side tree are physical direct children. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1066
open S10 P801

/-- An open set with nonempty frontier does not contain its frontier. -/
theorem frontier_not_subset {U : Set ST3.Sphere} (hU : IsOpen U)
    (hn : (frontier U).Nonempty) : ¬ frontier U ⊆ U := by
  obtain ⟨x, hx⟩ := hn
  exact fun h => (hU.frontier_eq ▸ hx).2 (h hx)

/-- The tree lemma `P1082.Gap2`: no wall lies between adjacent addresses. -/
theorem treeChildren : P1082.TreeChildren := by
  intro p h S hS W s D hW hD a i hia V X t u hV hX hVt hXu
  have ha : D.tree.active a := D.tree.parent_active i a hia
  have hXs := P209.sides (hS.1 X hX).1 u
  have hXtr : X.loop.trace ⊆ D.tree.domain a := by
    rw [← hXs.frontierA, hXu]
    exact frontier_subset_closure.trans (D.tree.child_closure i a hia)
  have hroot : D.tree.domain a ⊆ W.side s := by
    have := D.tree.domain_suffix a [] (by simpa using ha)
    rwa [List.append_nil, hD.1] at this
  refine ⟨hX, hVt ▸ hXtr, ?_⟩
  rintro ⟨Y, hY, hne, hYV, r, hXY, hYr⟩
  rw [hVt] at hYV hYr
  obtain ⟨b, r', hb0, hb, hYb⟩ := hD.2.2.2 Y hY (hYV.trans hroot)
  have hYs := P209.sides (hS.1 Y hY).1 r
  have hYn : (Y.loop.trace).Nonempty := (P209.simple_trace_nontrivial (hS.1 Y hY).1.1).nonempty
  have hXn : (X.loop.trace).Nonempty := (P209.simple_trace_nontrivial (hS.1 X hX).1.1).nonempty
  by_cases hr : Y.side r = D.tree.domain b
  · have hfb : frontier (D.tree.domain b) = Y.loop.trace := by rw [← hr, hYs.frontierA]
    have hfi : frontier (D.tree.domain (i :: a)) = X.loop.trace := by rw [← hXu, hXs.frontierA]
    -- the cell `i :: a` meets the cell `b`
    obtain ⟨x, hx⟩ := hXn
    have hxb : x ∈ D.tree.domain b := hr ▸ hXY hx
    have hxc : x ∈ closure (D.tree.domain (i :: a)) := frontier_subset_closure (hfi ▸ hx)
    obtain ⟨y, hyb, hyi⟩ := mem_closure_iff.1 hxc _ (D.tree.isOpen b) hxb
    have hya : y ∈ D.tree.domain a :=
      D.tree.child_closure i a hia (subset_closure hyi)
    have hnab : ¬ b <:+ a := by
      rintro ⟨c, hc⟩
      have h1 : D.tree.domain a ⊆ D.tree.domain b := by
        rw [← hc]; exact D.tree.domain_suffix c b (hc ▸ ha)
      exact frontier_not_subset (D.tree.isOpen b) (hfb ▸ hYn) (hfb ▸ hYV.trans h1)
    rcases P1082.overlap_suffix D.tree hb hia hyb hyi with h1 | h1
    · rcases List.suffix_cons_iff.1 h1 with h2 | h2
      · apply hne
        apply P209.loop_eq_of_trace_eq (hS.1 Y hY).1.1 (hS.1 X hX).1.1
        rw [← hfb, ← hfi, h2]
      · exact hnab h2
    · obtain ⟨c, hc⟩ := h1
      have h2 : D.tree.domain b ⊆ D.tree.domain (i :: a) := by
        rw [← hc]; exact D.tree.domain_suffix c _ (hc ▸ hb)
      exact frontier_not_subset (D.tree.isOpen _) (hfi ▸ ⟨x, hx⟩)
        (hfi ▸ (hr ▸ hXY).trans h2)
  · -- the represented side is the other one: the whole sphere would lie in `W.side s`
    have hr' : r' = r.opp := by
      cases r <;> cases r' <;> first | rfl | exact absurd hYb hr
    have hbs : Y.side r.opp ⊆ W.side s := by
      rw [← hr', hYb]
      have := D.tree.domain_suffix b [] (by simpa using hb)
      rwa [List.append_nil, hD.1] at this
    have hWs := P209.sides (hS.1 W hW).1 s
    obtain ⟨x, hx⟩ := (P209.sides (hS.1 W hW).1 s.opp).connA.nonempty
    have hxW : x ∈ W.side s := by
      by_cases hxt : x ∈ Y.loop.trace
      · exact hroot (hYV hxt)
      · rcases (hYs.union ▸ hxt : x ∈ Y.side r ∪ Y.side r.opp) with h1 | h1
        · exact hroot (hYr h1)
        · exact hbs h1
    exact hWs.disj.le_bot ⟨hxW, hx⟩

end CriticalFK.P1066
