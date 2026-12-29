import CriticalFK.P07Definitions
import IGBlueprint.Lib.N22_1MarkovCore

noncomputable section
open MeasureTheory IGBlueprint

namespace CriticalFK.P07

theorem band_le_strip (w a : ℝ) : band w a ≤ strip := inf_le_left

theorem strip_admissible : LQGMetric.ZBAdmissible strip :=
  LQGMetric.zbAdmissible_of_subset_H fun _ hz => hz.1

instance stripLaw_probability : IsProbabilityMeasure stripLaw :=
  IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw strip_admissible
    locallyIntegrableOn_zero

theorem stripLaw_isGFF : LQGMetric.IsZeroBoundaryGFF strip id stripLaw :=
  IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero strip_admissible

theorem measurable_band_restriction (w a : ℝ) :
    Measurable (restrictField (U := strip) (band w a)) :=
  IGBlueprint.Lib.N25_2.measurable_restrictField (band_le_strip w a)

theorem measurable_joint_restriction {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    Measurable (fun h : Fld strip => fun i => restrictField (band w (a i)) h) :=
  Measurable.of_eval fun i => measurable_band_restriction w (a i)

instance jointLaw_probability {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    IsProbabilityMeasure (jointLaw w a) := by
  unfold jointLaw
  infer_instance

instance productLaw_probability {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    IsProbabilityMeasure (productLaw w a) := by
  unfold productLaw
  infer_instance

end CriticalFK.P07
