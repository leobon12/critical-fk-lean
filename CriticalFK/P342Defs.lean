import CriticalFK.S15StatementsLocal

/-! P342: the repaired gauge field. The lateral part of a cylinder sample is a distribution on the WHOLE plane, so the
cylinder field in the coordinate of ℂ, the two charts and the charge can all be written for plane fields. In the text of
S15 the last chart `z ↦ z - end` was applied to a field of the punctured plane with source window ℂ; it does not map ℂ into
the punctured plane, so `comp` took its default value there (see `P342False.lean`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P342
open S15

/-- The critical cylinder shape in the coordinate of ℂ, as a distribution on the whole plane; the radial part is locally
integrable at 0 almost surely. Its restriction to the punctured plane is `S01.cylinderShape 0`. -/
def planeShape (ω : S01.ShapeSample) : PlaneField :=
  ω.2.2 - regular ⊤ (fun z => S01.radialDeficit 0 ω (Real.log ‖z‖))

/-- The same field as in the text (translation, height, charge two, finite end), written with charts of ℂ onto ℂ. -/
def gaugeField (ω : GaugeSample) : PlaneField :=
  MoT.S03F1.comp ⊤ (fun z => z - gaugeEnd ω)
    (shift (MoT.S03F1.comp ⊤ (fun z => (Real.exp (-ω.1.1.1.2) : ℂ) * z) (planeShape ω.1.1.1.1)) ω.1.1.2 -
      regular ⊤ (fun z => 2 * Real.log ‖z‖))

def gaugePair (U : Window) (ω : GaugeSample) : LocalPair U :=
  (restrictField U (gaugeField ω), S10.localField U ω.2)

def prototypePairLaw (U : Window) (R : ℝ) : Measure (LocalPair U) :=
  (exteriorGauge R).map (gaugePair U)

/-- U8.2-localclass with the repaired field; the text is otherwise unchanged. -/
def U8_2_localclass : Prop :=
  ∀ (U : Window) (R : ℝ) (ρ : Test U),
    IsCompact (closure (points U)) → closure (points U) ⊆ Metric.ball 0 R →
    (∫ z : ℂ, ρ z) = 1 →
    IsProbabilityMeasure (exteriorGauge R) ∧
    Measurable (gaugePair U) ∧
    S14.SameFieldClass (prototypePairLaw U R) (ordinaryPairLaw U ρ)

end CriticalFK.P342
