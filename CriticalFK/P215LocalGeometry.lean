import CriticalFK.P215Local
import CriticalFK.P215Regularity

/-! Compactness and local connections from P6.1. The dependency-comment
repair has been accepted in `S10StatementsGraph.lean`. -/
noncomputable section
open MeasureTheory Filter Set Topology IGBlueprint
namespace CriticalFK.P215
open S10

theorem L6_9_local_of_geometry (h1 : CriticalFK.S10.P6_1) :
    CriticalFK.S10.L6_9_local := by
  filter_upwards [L6_9_regular_of h1] with J hreg
  intro W hW s _
  exact compact_short_of_simple_null_family (hreg W hW s).1 (hreg W hW s).2

/-- The proposition body is unchanged; the statement now lists P6.1. -/
theorem L6_9_local_of (h1 : CriticalFK.S10.P6_1) : CriticalFK.S10.L6_9_local :=
  L6_9_local_of_geometry h1

end CriticalFK.P215
