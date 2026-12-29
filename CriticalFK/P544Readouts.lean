import CriticalFK.I01StatementsActual8

/-! Borel profile readouts for the repaired exact-area experiment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P544

theorem measurable_lowerProfile {Ω : Type} [MeasurableSpace Ω]
    {W : ℕ → Type} (a : Ω → S12.ObservationArray W)
    (ha : ∀ j q k, Measurable (fun ω => (a ω).value j q k)) (q : ℕ) :
    Measurable (fun ω => (a ω).lowerProfile q) :=
  Measurable.iSup fun k => Measurable.liminf fun j => ha j q k

theorem measurable_upperProfile {Ω : Type} [MeasurableSpace Ω]
    {W : ℕ → Type} (a : Ω → S12.ObservationArray W)
    (ha : ∀ j q k, Measurable (fun ω => (a ω).value j q k)) (q : ℕ) :
    Measurable (fun ω => (a ω).upperProfile q) :=
  Measurable.iSup fun k => Measurable.limsup fun j => ha j q k

theorem supportedOutput_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : I01.SpatialData Ω) (T : ℕ → ℝ) (hx : I01.HasObservationLimits x T)
    (h : I01.HasFieldCompanion x) (b : ℕ) :
    Measurable ((I01.supportedExperiment x T h).output b) := by
  refine Measurable.of_eval fun q => ?_
  exact (measurable_lowerProfile _ hx.1 _).prodMk (measurable_upperProfile _ hx.1 _)

theorem supportedOutput_measurable_of_common {Ω : Type} [MeasurableSpace Ω]
    (x : I01.SpatialData Ω) (T : ℕ → ℝ) (hx : I01.IsCommonExtractionAt x T)
    (h : I01.HasFieldCompanion x) (b : ℕ) :
    Measurable ((I01.supportedExperiment x T h).output b) :=
  supportedOutput_measurable x T hx.2.2.1 h b

theorem protectedSet_isCompact {Ω : Type} [MeasurableSpace Ω]
    (x : I01.SpatialData Ω) (T : ℕ → ℝ) (h : I01.HasFieldCompanion x) (b : ℕ) :
    IsCompact ((I01.supportedExperiment x T h).protectedSet b) :=
  isCompact_closedBall _ _

end CriticalFK.P544
