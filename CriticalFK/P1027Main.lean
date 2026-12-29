import CriticalFK.P987Plan
import CriticalFK.P1027Cell
import CriticalFK.P1027Field
import CriticalFK.P1027Seen

/-! P1027: `P987.Gap2`, the loops in the final cells of a tree with zero boundary values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1027
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P609 CriticalFK.P38 CriticalFK.P987

/-- **Final cells**: the boundary of the cell and the fresh nested loops. -/
theorem finalCells (h : S43.U6_1a) (hc : NodeCharts) : FinalCells := by
  intro k hk h0 N hN
  filter_upwards [hc k hk N hN, ae_snd hk h0 hN (ae_D (ae_closed_cell h bdd 0)), ae_snd hk h0 hN (L_raw h)]
    with q h1 h2 h3 hM ν hν
  obtain ⟨n, hi, hp, hl⟩ := hM.1 ν hν
  have hg : Gd ((TK k one).ch ν q.1) := (ok1 hk).gd ν q.1
  have hs : (sta k ν).val.2 = (sta k ν).val.1 := by
    obtain ⟨x, -, hx, -⟩ := leaf_val (bd_leaf hν)
    rw [hx]
  have hst : nodeState dWin 0 (Dk q.2) [n] = (S10.cell dWin (S44.loopLayer q.2) n, (sta k ν).val.1) := by
    rw [nodeState_singleton]; exact Prod.ext rfl hl
  have h4 := h2 n ((activeNode_singleton dWin 0 (Dk q.2) n).2 hi)
  rw [hst] at h4
  obtain ⟨b, hb, hb0⟩ := h4
  rw [h3]
  exact seen_edge (φ := TT') (image_cell hg hp) (region_frontier hg) b hb hb0
    (h1 ν hs hν.2 _ _ hp (field_cell hg hp (cell_subset _ _ _) q.2))

/-- The second gap of the plan of P987. -/
theorem Gap2_of : CriticalFK.P987.Gap2 := finalCells

#print axioms Gap2_of
end CriticalFK.P1027
