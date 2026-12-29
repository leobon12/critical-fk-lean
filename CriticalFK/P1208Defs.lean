import CriticalFK.P1065Plan

/-! Repair of `P1065.IsOverlap`. The law of the common
field must be the auxiliary law under the measure for which the OTHER record is
fresh. The experiment itself may be that measure conditioned on an event of the
base record ("a base wall exists"). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1208
open S10 P801 P1018 P1065

/-- The repaired text of `P1065.IsOverlap`. `M` is the law before the base wall
is known to exist, `A` the event of its existence. -/
structure IsOverlap (d : Overlap) (P : Measure d.Ω) : Prop where
  isBase : IsBase d P
  lift : ∀ᵐ ω ∂P, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)
  measurable_shifts : Measurable d.shifts
  other : ∃ (M : Measure d.Ω) (A : Set d.Ω),
    IsProbabilityMeasure M ∧ MeasurableSet[d.base] A ∧ P = ProbabilityTheory.cond M A ∧
    M.map (fun ω => reduceField commonPeriod (d.K ω)) = auxiliaryLaw ∧
    (∀ᵐ ω ∂M, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)) ∧
    ∃ (𝒪 : MeasurableSpace d.Ω) (g : d.Ω → PlaneField),
    @MeasurableSpace.CountablyGenerated d.Ω 𝒪 ∧ Measurable[𝒪] d.other ∧
    FullRecordOn (mΩ := d.mΩ) 𝒪 M ⊤ d.G d.K' g d.V ∧
    Measurable[𝒪] (fun ω => if ω ∈ d.G then 0 else d.K' ω) ∧
    (∀ᵐ ω ∂M, ω ∈ d.G → (d.other ω).Valid ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (d.V ω) →
        g ω φ = (d.other ω).datum d.oside * mass φ) ∧
    LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => reduceField commonPeriod (d.K ω)) inferInstance)
      (d.child ⊔ MeasurableSpace.comap d.K inferInstance)
      (𝒪 ⊔ MeasurableSpace.comap d.K' inferInstance) M

/-- The repaired text of `P1065.Gap4`. -/
def Gap4 : Prop := S43.U6_1a → JointLocality →
  ∀ (d : Overlap) (P : Measure d.Ω), IsOverlap d P → ∃ ℛ g v, IsMeeting d P ℛ g v

end CriticalFK.P1208
