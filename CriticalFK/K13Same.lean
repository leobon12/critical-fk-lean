import CriticalFK.K13Defs
import CriticalFK.P598Slice
import CriticalFK.P705Paint

/-! K13: the small definitions of `K13Defs.lean` are those of I01 and P598 (`rfl`), and the clause `field` says that J' is drawn by the
painted kernel `P705.paintedKernel .marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

example : Input = I01.SurfaceInput := rfl
theorem frame_eq (s : S09.SphereSample) : I01.gaugeMap .marks s = frame s := rfl
theorem framed_eq (s : S09.SphereSample) : I01.gaugeTarget .marks s = framed s := rfl
theorem realField_eq (v : Input) : P598.realField .marks v = realField v := rfl
theorem paintSample_eq : @I01.paintSample = @paintSample := rfl
theorem ballUnion_eq : I01.ballUnion = ballUnion := rfl
theorem kid_eq : P598.kid = kid := rfl
theorem nodeAt_eq : P598.nodeAt = nodeAt := rfl
theorem sideOf_eq : P598.sideOf = sideOf := rfl
theorem lifeOf_eq : P598.lifeOf = lifeOf := rfl
theorem signOf_eq : P598.signOf = signOf := rfl
theorem sourceOf_eq : P598.sourceOf = sourceOf := rfl
theorem placed_eq : P598.placed = placed := rfl
theorem cellSet_eq : I01.cellSet = placed := rfl
theorem core_eq (v : Input) (a : S12.Address) : P598.core .marks v a = core v a := rfl
example : P598.Slice = Slice := rfl
theorem alone_eq : P598.alone = alone := rfl
theorem depth_eq : P598.depth = depth := rfl
theorem present_eq : P598.present = present := rfl
theorem caller_eq : P598.caller = caller := rfl
theorem branchOf_eq : P598.branchOf = branchOf := rfl

theorem chartCells_eq (v : Input) (a : S12.Address) (i : ℕ) :
    I01.chartCells .marks v a i = decide (frame v.2.1.1.1 '' placed v a ∩ ballUnion i).Nonempty := rfl

end CriticalFK.K13
