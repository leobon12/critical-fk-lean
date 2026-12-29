import CriticalFK.I01DefsActualGerms
import CriticalFK.P203FieldCoordinates
import CriticalFK.P192Standard
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The uncompleted full-input spaces used for the actual birth coupling. -/
noncomputable section
open MeasureTheory ProbabilityTheory IGBlueprint

namespace CriticalFK.P556

theorem germSample_standardBorel (M : Type) [MeasurableSpace M]
    [StandardBorelSpace M] : StandardBorelSpace (I01.GermSample M) := by
  let := P206.auxiliary_standardBorel
  let : StandardBorelSpace I01.SphereMap := by infer_instance
  infer_instance

theorem rawGermSample_standardBorel : StandardBorelSpace (I01.GermSample I01.PalmSample) := by
  let : ∀ k, StandardBorelSpace (I01.FiniteSample k) := fun k => inferInstance
  let : StandardBorelSpace I01.PalmSample := P192.sigma_standard
  exact germSample_standardBorel _

theorem exactGermSample_standardBorel :
    StandardBorelSpace (I01.GermSample (Σ k : ℕ, I01.FiniteSample k)) := by
  let : ∀ k, StandardBorelSpace (I01.FiniteSample k) := fun k => inferInstance
  let : StandardBorelSpace (Σ k : ℕ, I01.FiniteSample k) := P192.sigma_standard
  exact germSample_standardBorel _

theorem measurable_germ_localFields {M : Type} [MeasurableSpace M]
    (μ : Measure (I01.GermSample M)) (unit : ℕ → ℝ) (x : ℂ) (n : ℕ) :
    Measurable ((I01.germDataOf μ unit).localFields x n) := by
  exact ((Lib.N25_2.measurable_restrictField le_top).comp
    (measurable_fst.comp measurable_fst)).prodMk
      ((P203.measurable_localField _).comp (measurable_snd.comp measurable_fst))

theorem germLocalPair_standardBorel (x : ℂ) (n : ℕ) :
    StandardBorelSpace (S15.LocalPair (S15.germWindow x n)) := by
  let : StandardBorelSpace (S10.LocalAuxiliaryField (S15.germWindow x n)) :=
    P203.local_auxiliary_standardBorel _ ⟨x, by
      change x ∈ Metric.ball x (1 / ((n : ℝ) + 1))
      exact Metric.mem_ball_self (by positivity)⟩
  infer_instance

end CriticalFK.P556

#print axioms CriticalFK.P556.germSample_standardBorel
#print axioms CriticalFK.P556.rawGermSample_standardBorel
#print axioms CriticalFK.P556.exactGermSample_standardBorel
#print axioms CriticalFK.P556.measurable_germ_localFields
#print axioms CriticalFK.P556.germLocalPair_standardBorel
