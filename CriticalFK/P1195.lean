import CriticalFK.P1195Loops
import CriticalFK.P1195Nodes
import CriticalFK.P1064Plan
import CriticalFK.P464Grid

/-! P1195: **outer traces**: seen from outside, the boundary of every cell of the nested tree
carries the height of the parent, in all charts. The proof uses the named steps of S44 about
one exploration of the unit disk; the two S44 premises of `P1064.Gap2` are not used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P1195

theorem outerTraces_of (hF : S43.U6_1a) (hT : S44.Q13_transport) (h2 : S44.CritMap_exists)
    (h3 : S44.Q13_trunk) (h4 : S44.Q13_loops) (h5 : S44.Q13_dense) (h6 : S44.Q13_grid) :
    P1064.OuterTraces := by
  refine outer_of hF (fun c => loops_of_stages ⟨hF.1, hF.2.1⟩ (stages_at hF hT h2 h3 h4 h5 h6 c))
    fun U hU c S hS A hA => ?_
  filter_upwards [centering hU.2 hS hA] with h hh n hn hcl
  exact centered_of_prof (hU.2.subset (subset_closure.trans hcl)) hcl (hh n hn hcl)

/-- **The task.** `S44.Q13_grid` follows from the other steps (`P464.Q13_grid_of`). -/
theorem Gap2_of (hT : S44.Q13_transport) (h2 : S44.CritMap_exists) (h3 : S44.Q13_trunk)
    (h4 : S44.Q13_loops) (h5 : S44.Q13_dense) : CriticalFK.P1064.Gap2 :=
  fun hF _ _ => outerTraces_of hF hT h2 h3 h4 h5 (P464.Q13_grid_of hT h2 h3 h4 h5 hF)

end CriticalFK.P1195
