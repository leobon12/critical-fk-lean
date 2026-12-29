import CriticalFK.P1894Moves
import CriticalFK.P1758Moved

/-! P1894: what is used of almost every auxiliary field: valid walls, no loop of both parities, and the walls seen from every shell. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open I01 P1602 P1759 P1761 P1758
open S10 (Occurs walls ValidSystem AuxiliaryField auxiliaryLaw SameSystem)

/-- What is used of one field. -/
structure Nice (J : AuxiliaryField) : Prop where
  valid : ValidSystem false (walls false J)
  parity : ∀ W V, Occurs (walls false J) W → Occurs (walls true J) V → W.loop.trace ≠ V.loop.trace
  moved : ∀ c : S15.GridCode, SameSystem (P1018.mapSystem (aff c).symm (walls false J)) (walls false (P1915.pull (shellShift c) ((P557.ringAt c).radius : ℂ) J))

theorem nice_ae (H : WallInputs) (M : MapInputs) : ∀ᵐ J ∂auxiliaryLaw, Nice J := by
  filter_upwards [(H.six.2.1 false).1.2.2, parities_differ H.six.1 H.six.2.1,
    ae_all_iff.2 fun c : S15.GridCode => P1915.pull_walls H M (shellShift c) (radius_ne c)] with J a b c using ⟨a, b, c⟩

end CriticalFK.P1894
