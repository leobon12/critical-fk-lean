import CriticalFK.P52DiskLimits
import CriticalFK.P53Circle
import CriticalFK.P59Probability
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

def slowScale (ε : ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.log (1 / ε)))

theorem slowScale_nonneg (ε : ℝ) : 0 ≤ slowScale ε := Real.sqrt_nonneg _

theorem log_inverse_tendsto : Tendsto (fun ε : ℝ => Real.log (1 / ε))
    (𝓝[>] 0) atTop := by
  simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem slowScale_tendsto : Tendsto slowScale (𝓝[>] 0) atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp log_inverse_tendsto)

theorem slowScale_sq (ε : ℝ) : slowScale ε ^ 2 = Real.sqrt (Real.log (1 / ε)) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem disk_scaled_additive (H : L2_2) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (φ : C(ℂ, ℝ)) (hφ : TestIn (diskWindow z r) φ) :
    TendstoInMeasure (diskLaw z r)
      (fun ε h => slowScale ε * additivePair h ε φ) (𝓝[>] 0) (fun _ => 0) := by
  letI := disk_probability z hr
  have ht := P59.inMeasure_mul_vanishing
    (fun ε => (P53.measurable_additivePair _ ε φ).aemeasurable.const_mul
      (Real.sqrt (Real.log (1 / ε))))
    (((diskLimits H z hr).2.2.2.2 φ hφ).1)
    (tendsto_inv_atTop_zero.comp slowScale_tendsto)
  apply TendstoInMeasure.congr' _ (Eventually.of_forall fun _ => rfl) ht
  filter_upwards [slowScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with ε he
  exact ae_of_all _ fun h => by
    dsimp only [Function.comp_apply]
    rw [← slowScale_sq, pow_two, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ he.ne', one_mul]

#print axioms disk_scaled_additive
end CriticalFK.P52
