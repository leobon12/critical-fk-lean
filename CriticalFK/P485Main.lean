import CriticalFK.P485Mesh
import CriticalFK.P485Exists

/-! P485: `S48.TreeMesh` (p. 66), the last clause of `S48.PieceGeometry` gives the rule for the lengths of paths. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P485
open S48

theorem TreeMesh_of (h1 : CriticalFK.S04.L4_4_joint) (h2 : CriticalFK.S04.L4_4_limit) (h3 : CriticalFK.S06.L4_9)
    (h4 : CriticalFK.S06.U4_7_whole) : CriticalFK.S48.TreeMesh := fun _ _ _ hT =>
  mesh_core h1 h2 h3 h4 hT (hT.2.2.2.2.2.2.2.mono fun _ h _ _ hc => (piece_geometry h hc).2.2.2.2.2)

end CriticalFK.P485

#print axioms CriticalFK.P485.TreeMesh_of
