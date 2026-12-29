import CriticalFK.P491CircleMap

/-! The orientation of the cyclic parameter on a positive jump boundary. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

def ringOrientation (a : F14.Side) : LoopCircle ≃ₜ LoopCircle :=
  if a = .left then Homeomorph.neg _ else Homeomorph.refl _

def orientedJump {d : S05.PinchDisk S05.D} (hd : S07.JordanJump d) (a : F14.Side) : ParametrizedLoop :=
  P12.reparam (jumpTour hd) (ringOrientation a)

lemma orientedJump_apply {d : S05.PinchDisk S05.D} (hd : S07.JordanJump d) (a : F14.Side)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    orientedJump hd a (t : LoopCircle) =
      OnePoint.some (d.image ((if a = .left then 1-t else t)*d.perimeter)) := by
  cases a with
  | left =>
    change jumpTour hd (-(t : LoopCircle)) = _
    have he : ((1-t : ℝ) : LoopCircle) = -(t : LoopCircle) := by
      rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
    rw [← he,jumpTour_apply hd (show 1-t ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [ht.1,ht.2])]
    rfl
  | right => exact jumpTour_apply hd ht

lemma orientedJump_loop {d : S05.PinchDisk S05.D} (hd : S07.JordanJump d) (a : F14.Side) :
    loopOf (orientedJump hd a) = loopOf (jumpTour hd) := by
  apply P192.loopOf_eq_of_range
  · exact (jumpTour_injective hd).comp (ringOrientation a).injective
  · exact jumpTour_injective hd
  · change range ((jumpTour hd) ∘ ringOrientation a) = range (jumpTour hd)
    rw [(ringOrientation a).surjective.range_comp]

end CriticalFK.P491
