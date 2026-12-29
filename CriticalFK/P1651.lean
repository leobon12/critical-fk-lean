import CriticalFK.P1651Mesh
import CriticalFK.P1651Balance
import CriticalFK.P1651Requests

/-! P1651: `P1382.Gap3`: the exploration moduli and the finite requests pass to every recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1651
open I01

theorem mesh_transfers : P1382.Transfers fun _ _ y => ExplorationMesh y.primary := by
  intro κ Ω _ x hx hs
  obtain ⟨e,he,h⟩ := (sweep_transfers.and (end_transfers.and (central_transfers.and
    (slices_transfers.and (ringBalance_transfers.and sliceBalance_transfers))))) κ Ω x hx hs
  refine ⟨e,he,fun Ω' _ y r hf => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h Ω' y r hf
  change ∀ᵐ ω ∂y.primary.law, _
  filter_upwards [h1, h2, h3, h4, h5, h6] with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,fun ε hε => ⟨h3 ε hε,h4 ε hε⟩,h5,h6⟩

theorem Gap3_of : P1382.Gap3 := mesh_transfers.and requests_transfers

end CriticalFK.P1651
