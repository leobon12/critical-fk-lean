import CriticalFK.S10DefsSweep

noncomputable section
open MeasureTheory Set IGBlueprint
namespace CriticalFK.S10

/-- A complete interior crosscut of the canonical half-layer. This intrinsic
object does not select a boundary source after seeing the fresh field. -/
def CanonicalCrosscut (N : HalfNode) (a : Curve) : Prop :=
  Crosscut (onSphere N.domain) a ∧
    a.trace ⊆ pt '' (halfLayer N.domain N.mean N.field).trace

/-- New contact in the open caller, excluding its previously drawn rim. -/
def HitByCanonicalCrosscut (N : HalfNode) (V : Wall) : Prop :=
  ∃ a, CanonicalCrosscut N a ∧
    (a.trace ∩ V.loop.trace ∩ onSphere N.domain).Nonempty

example (N : HalfNode) (a : Curve) (h : CanonicalCrosscut N a) :
    a.openTrace ⊆ onSphere N.domain := h.1.2.1

end CriticalFK.S10
