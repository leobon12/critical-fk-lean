import CriticalFK.P418Vertex
import CriticalFK.P39ST1
import CriticalFK.P418Target

/-! P418: the finite uniformization. Since the switch all definitions use `ST4.uniformization` itself, so the
former comparison with the open theorems of ST1 is not needed any more; the two names stay for the files which use them. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418
open ST1

variable {n : ℕ+}

theorem uniformization_spec (M : PlanarMap n) (x : MarkTriple M.val) :
    IsNormalized M.val x (ST4.uniformization M x) :=
  ST4.uniformization_spec_of P266.uniformizationExists M x

theorem uniformization_eq (M : PlanarMap n) (x : MarkTriple M.val) :
    ST4.uniformization M x = ST4.uniformization M x := rfl

end CriticalFK.P418
