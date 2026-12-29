import CriticalFK.P562Probability
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562

/-- The cutoff formula is valid at zero and at every finite density. -/
theorem cutoff_mul (d t : ℝ≥0∞) (hd : d ≠ ∞) :
    min 1 (t / d) * d = min d t := by
  by_cases h0 : d = 0
  · simp [h0]
  · rw [min_mul, one_mul, ENNReal.div_mul_cancel h0 hd]

/-- The exact localized measure identity follows from absolute continuity.
No assumption about a particular version of the Radon--Nikodym derivative
is needed, including on null sets where that version can be infinite. -/
theorem truncated_density {E : Type*} [MeasurableSpace E]
    (A R : Measure E) [IsFiniteMeasure A] [IsFiniteMeasure R]
    (h : A ≪ R) (m : ℕ) :
    Measurable (fun e => min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e)) ∧
    Measurable (fun e => (min (A.rnDeriv R e) ((m : ℝ≥0∞) + 1)).toReal) ∧
    A.withDensity (fun e => min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e)) =
      R.withDensity (fun e => ENNReal.ofReal
        ((min (A.rnDeriv R e) ((m : ℝ≥0∞) + 1)).toReal)) := by
  have hd := Measure.measurable_rnDeriv A R
  have hc : Measurable (fun e => min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e)) :=
    measurable_const.min (measurable_const.div hd)
  refine ⟨hc, (hd.min measurable_const).ennreal_toReal, ?_⟩
  calc
    _ = (R.withDensity (A.rnDeriv R)).withDensity
        (fun e => min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e)) := by
      rw [Measure.withDensity_rnDeriv_eq A R h]
    _ = R.withDensity (fun e => A.rnDeriv R e *
        min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e)) :=
      (withDensity_mul R hd hc).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top A R] with e he
      rw [mul_comm, cutoff_mul _ _ he.ne, ENNReal.ofReal_toReal]
      exact (lt_of_le_of_lt (min_le_right _ _) (by finiteness)).ne

end CriticalFK.P562
