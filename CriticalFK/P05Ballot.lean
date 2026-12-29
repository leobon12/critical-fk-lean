import MinkowskiContent.Killed.Drift
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MinkowskiContent.Killed
open scoped NNReal ENNReal

namespace CriticalFK.P05

/-- The reflection principle supplies the extra inverse time factor. -/
lemma killed_density_le {t : ℝ} (ht : 0 < t) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    killedDens t y z ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * y * z / t) := by
  rw [killedDens_eq_mul ht]
  have h1 : heatDens t (z - y) ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by
    unfold heatDens
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.2
    rw [neg_div]
    exact neg_nonpos.2 (by positivity)
  have h2 : 1 - Real.exp (-(2 * y * z / t)) ≤ 2 * y * z / t := by
    have := Real.add_one_le_exp (-(2 * y * z / t))
    linarith
  have h3 : 0 ≤ 1 - Real.exp (-(2 * y * z / t)) := by
    apply sub_nonneg.2
    apply Real.exp_le_one_iff.2
    exact neg_nonpos.2 (by positivity)
  exact mul_le_mul h1 h2 h3 (by positivity)

lemma lintegral_x_exp_neg :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * Real.exp (-z)) ≤ 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) two_pos zero_lt_one
  norm_num [Real.Gamma_two] at h
  have hi : IntegrableOn (fun z : ℝ => z * Real.exp (-z)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [h]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hi, h]
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_nonneg hz.le (Real.exp_pos _).le

/-- The killed exponential moment at drift two. This estimate is uniform in
both the endpoint and the starting barrier height. -/
theorem ballot_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B)
    (hlaw : P.map B = BouRabeeGwynne.realWienerLaw)
    {L : ℝ} (hL : 0 ≤ L) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ ω in {ω | ∀ u ≤ t, 0 < L + 2 * u + B ω u},
        ENNReal.ofReal (Real.exp (-(3 * (L + 2 * t + B ω t)))) ∂P ≤
      ENNReal.ofReal (Real.exp (-2 * L - 2 * t) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  rw [setLIntegral_survSet_drift_eq_of_map hB hlaw 2 L ht
    (show Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-(3 * z)))) by fun_prop)]
  have ht' : 0 < (t : ℝ) := ht
  set A := Real.exp (-2 * L - 2 * t) *
    (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ENNReal.ofReal A *
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * Real.exp (-z)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-(3 * z)) * Real.exp (2 * (z - L) - 2 ^ 2 * t / 2) =
          Real.exp (-2 * L - 2 * t) * Real.exp (-z) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold killedDriftDens
      rw [← mul_assoc, he]
      calc
        _ ≤ Real.exp (-2 * L - 2 * t) * Real.exp (-z) *
            ((Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L * z / t)) :=
          mul_le_mul_of_nonneg_left (killed_density_le ht' hL hz.le) (by positivity)
        _ = A * (z * Real.exp (-z)) := by dsimp [A]; ring
    _ ≤ ENNReal.ofReal A * 1 := mul_le_mul_right lintegral_x_exp_neg _
    _ = _ := mul_one _

end CriticalFK.P05
