import CriticalFK.S13StatementsDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace CriticalFK.P306

/-- A bounded density against a probability measure has finite mass. -/
theorem finite_weight {E : Type*} [MeasurableSpace E]
    (R : Measure E) [IsProbabilityMeasure R] (w : E → ℝ) (C : ℝ)
    (hw : ∀ e, w e ≤ C) :
    IsFiniteMeasure (R.withDensity (fun e => ENNReal.ofReal (w e))) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ e, ENNReal.ofReal (w e) ∂ R) ≤ ∫⁻ _ : E, ENNReal.ofReal C ∂ R :=
      lintegral_mono (fun e => ENNReal.ofReal_le_ofReal (hw e))
    _ < ∞ := by simp

/-- Extend the weighted test continuously and boundedly off the allowed weight interval. -/
def weightedTest {E : Type*} [TopologicalSpace E]
    (f : BoundedContinuousFunction E ℝ) (C : ℝ) (hC : 0 ≤ C) :
    BoundedContinuousFunction (E × ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => min C (max 0 p.2) * f p.1)
    ((continuous_const.min (continuous_const.max continuous_snd)).mul
      (f.continuous.comp continuous_fst)) (C * ‖f‖)
    (by
      intro p
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_min hC (le_max_left _ _))]
      exact mul_le_mul (min_le_left _ _) (f.norm_coe_le_norm _)
        (norm_nonneg _) hC)

/-- The lifted test integral is exactly the integral against the weighted measure. -/
theorem integral_weightedTest {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (R : Measure E) (w : E → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ e, 0 ≤ w e ∧ w e ≤ C)
    (f : BoundedContinuousFunction E ℝ) :
    (∫ p, weightedTest f C hC p ∂ R.map (fun e => (e, w e))) =
      ∫ e, f e ∂ R.withDensity (fun e => ENNReal.ofReal (w e)) := by
  have hg : Measurable (fun e => (e, w e)) := measurable_id.prodMk hw
  rw [integral_map hg.aemeasurable
    (weightedTest f C hC).continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with e
  simp [weightedTest, max_eq_right (hb e).1, min_eq_right (hb e).2,
    ENNReal.toReal_ofReal (hb e).1]

/-- Joint convergence with a uniformly bounded density gives weak convergence of the tilts. -/
theorem U7_4_weighted_of : S13.U7_4_weighted := by
  intro E _ _ _ R R₀ w w₀ C hR hR₀ hw hw₀ hC hb hb₀ hlim
  let : ∀ j, IsProbabilityMeasure (R j) := hR
  let : IsProbabilityMeasure R₀ := hR₀
  refine ⟨(fun j => finite_weight (R j) (w j) C (fun e => (hb j e).2)),
    finite_weight R₀ w₀ C (fun e => (hb₀ e).2), ?_⟩
  intro f
  have h := hlim.2.2 (weightedTest f C hC)
  simpa only [integral_weightedTest _ _ (hw _) C hC (hb _) f,
    integral_weightedTest R₀ w₀ hw₀ C hC hb₀ f] using h

end CriticalFK.P306
