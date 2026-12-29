import CriticalFK.P31Definitions
import MoT.POIA

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

@[simp] lemma positiveWeight_false (r : ℝ) : positiveWeight false r = 1 := rfl

@[simp] lemma positiveWeight_one (skew : Bool) : positiveWeight skew 1 = 1 := by
  cases skew <;> simp [positiveWeight]

lemma continuous_positiveWeight (skew : Bool) : Continuous (positiveWeight skew) := by
  cases skew with
  | false => exact continuous_const
  | true => exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg

lemma measurable_levyDensity (c r : ℝ) (skew : Bool) :
    Measurable (levyDensity c r skew) := by
  unfold levyDensity
  exact (measurable_const.mul
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)).mul
    (measurable_id.abs.pow_const _)

instance sigmaFinite_levyMeasure (c r : ℝ) (skew : Bool) :
    SigmaFinite (levyMeasure c r skew) :=
  SigmaFinite.withDensity_ofReal _

instance sigmaFinite_intensity (c r : ℝ) (skew : Bool) :
    SigmaFinite (intensity c r skew) := by
  unfold intensity
  infer_instance

theorem poisson_exists (c : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N : Ω → Measure JumpSpace),
      IsProbabilityMeasure P ∧ Measurable N ∧
        MoT.Lev.IsPoisson N (intensity c 1 false) P :=
  MoT.POIA.exists_poisson (intensity c 1 false)

end CriticalFK.P31
