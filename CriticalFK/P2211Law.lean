import CriticalFK.P2211One
import CriticalFK.P2037
import CriticalFK.P2036
import CriticalFK.P2161
import CriticalFK.P1992

/-! P2211, part 4: **almost every exploration is `Ok`**, for surfaces of every kind. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2211
open CriticalFK.I01
open K13 (Data Input IsExploration)
open P1552 (Full Tour)

/-- The earlier statements which are used. -/
structure Named : Prop where
  steps : P2161.Steps
  tree : CriticalFK.S48.TreeExists
  fan : CriticalFK.S48.FanTheorem

theorem Named.field (H : Named) : FieldInputMeasurable :=
  P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.steps.base.loops H.steps.base.walls.1)

theorem ok_every (H : Named) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, Ok w := by
  have i1 := K13.surface_finite hx
  have hF := H.field
  have B := H.steps.base
  have hs := K13.surface_onSphere hx
  filter_upwards [P1992.lower hF hx hq (P2072.room_ae B.loops B.sides B.walls B.signs B.line B.branches B.cuts B.mixed B.dense B.clock B.fork B.readout B.law _ q i1 hs hq),
    P1992.lower hF hx hq (P2206.nice_ae H.steps.ends hs hq), P1992.lower hF hx hq (P2037.splits_draw B _ q i1 hs hq),
    P2036.marks_every H.steps.ends.cut hF H.tree H.fan hx hq, P2037.coverings_every B hF hx hq] with w a b c d e
  exact ⟨a, b, c, fun V hV => (d V hV).births hV, e⟩

end CriticalFK.P2211
#print axioms CriticalFK.P2211.ok_every
