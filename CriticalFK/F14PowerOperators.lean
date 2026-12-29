import CriticalFK.F14NBPowers
import CriticalFK.F14KilledOperator

namespace CriticalFK.F14
open scoped ENNReal

lemma nb_positive_power_ennreal (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' j, (F10.nbKernel k j : ℝ≥0∞) * natPowerWeight θ j) ≤
      3 * natPowerWeight θ k := by
  have he : (∑' j, (F10.nbKernel k j : ℝ≥0∞) * natPowerWeight θ j) =
      ENNReal.ofReal (∑' j, (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ θ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (nbKernel_power_summable k hθ hθ1)]
    apply tsum_congr
    intro j
    simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, natPowerWeight]
  rw [he]
  have h := ENNReal.ofReal_le_ofReal (nbKernel_positive_power_bound k hθ hθ1)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    natPowerWeight] using h

lemma nb_negative_power_ennreal (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' j, (F10.nbKernel k j : ℝ≥0∞) * natPowerWeight (-θ) j) ≤
      3 * natPowerWeight (-θ) k := by
  have he : (∑' j, (F10.nbKernel k j : ℝ≥0∞) * natPowerWeight (-θ) j) =
      ENNReal.ofReal (∑' j, (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ (-θ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (nbKernel_negative_power_summable k hθ)]
    apply tsum_congr
    intro j
    simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, natPowerWeight]
  rw [he]
  have h := ENNReal.ofReal_le_ofReal (nbKernel_negative_power_bound k hθ hθ1)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    natPowerWeight] using h

end CriticalFK.F14
