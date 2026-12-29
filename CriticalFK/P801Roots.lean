import CriticalFK.P801TopologyDefs
import CriticalFK.P209Enc

/-! Root exhaustion adapters, moved from P1021Roots to avoid a cycle.
These are the already proved compactness arguments, not a proof of Gap6. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

/-- Arbitrarily small cells at a point give exhausting opposite sides.
Only validity and compactness are used; no Gibbs assertion is needed. -/
theorem rootExhaustion_of_smallCells {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {a : ST3.Sphere}
    (hc : ∀ ε > 0, ∃ W s, Occurs S W ∧ a ∈ W.side s ∧
      W.side s ⊆ Metric.ball a ε) : RootExhaustion a S := by
  intro K hK ha
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl a ha
  obtain ⟨W, s, hW, has, hsub⟩ := hc (ε / 2) (half_pos hε)
  have hw := P209.sides (hS.1 W hW).1 s
  have hcl : closure (W.side s) ⊆ Metric.closedBall a (ε / 2) :=
    closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  refine ⟨W, s.opp, hW, fun h => hw.disj.le_bot ⟨has, h⟩, ?_⟩
  intro x hx
  have hn : x ∉ closure (W.side s) := by
    intro h
    have hd : dist x a ≤ ε / 2 := Metric.mem_closedBall.mp (hcl h)
    have hb : x ∈ Metric.ball a ε := Metric.mem_ball.mpr
      (lt_of_le_of_lt hd (by linarith))
    exact hball hb hx
  have hnt : x ∉ W.loop.trace := fun h => hn (hw.clA h)
  exact (hw.union ▸ hnt : x ∈ W.side s ∪ W.side s.opp).resolve_left
    (fun h => hn (subset_closure h))

/-- The global two-sided certificate may select a common good root.
This avoids imposing exhaustion at an arbitrarily preselected point. -/
theorem exists_common_exhaustion {p q : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T)
    (hm : SmallCommonCells univ S T) :
    ∃ a, RootExhaustion a S ∧ RootExhaustion a T := by
  obtain ⟨Z, _, hd, hc⟩ := hm
  obtain ⟨a, ha⟩ := hd.nonempty
  refine ⟨a, rootExhaustion_of_smallCells hS ?_, rootExhaustion_of_smallCells hT ?_⟩
  · intro ε hε
    obtain ⟨W, V, s, t, hW, _, _, haw, hsub⟩ := hc a ⟨ha, mem_univ a⟩ ε hε
    exact ⟨W, s, hW, haw, hsub.trans inter_subset_left⟩
  · intro ε hε
    obtain ⟨W, V, s, t, _, hV, he, haw, hsub⟩ := hc a ⟨ha, mem_univ a⟩ ε hε
    exact ⟨V, t, hV, he ▸ haw, he ▸ hsub.trans inter_subset_left⟩

end CriticalFK.P801
