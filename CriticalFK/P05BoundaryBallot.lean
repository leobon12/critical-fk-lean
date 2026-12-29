import CriticalFK.P05Ballot

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MinkowskiContent.Killed
open scoped NNReal ENNReal

namespace CriticalFK.P05.Boundary

abbrev slope : ℝ := Real.sqrt 2

lemma slope_pos : 0 < slope := by positivity
lemma slope_sq : slope ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma slope_le_two : slope ≤ 2 := by
  nlinarith [slope_sq, slope_pos]

/-- The reflection factor at the critical slope for a one-dimensional set.
The third exponential moment suffices because the slope is at most two. -/
theorem ballot_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B)
    (hlaw : P.map B = BouRabeeGwynne.realWienerLaw)
    {L : ℝ} (hL : 0 ≤ L) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ ω in {ω | ∀ u ≤ t, 0 < L + slope * u + B ω u},
        ENNReal.ofReal (Real.exp (-(3 * (L + slope * t + B ω t)))) ∂P ≤
      ENNReal.ofReal (Real.exp (-slope * L - t) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  rw [setLIntegral_survSet_drift_eq_of_map hB hlaw slope L ht
    (show Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-(3 * z)))) by fun_prop)]
  have ht' : 0 < (t : ℝ) := ht
  set A := Real.exp (-slope * L - t) *
    (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ENNReal.ofReal A *
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * Real.exp (-z)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
      have hz0 : 0 ≤ z := hz.le
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-(3 * z)) *
          Real.exp (slope * (z - L) - slope ^ 2 * t / 2) =
          Real.exp (-slope * L - t) * Real.exp ((slope - 3) * z) := by
        rw [← Real.exp_add, ← Real.exp_add, slope_sq]
        congr 1
        ring
      have hzexp : Real.exp ((slope - 3) * z) ≤ Real.exp (-z) := by
        apply Real.exp_le_exp.2
        nlinarith [slope_le_two]
      unfold killedDriftDens
      rw [← mul_assoc, he]
      calc
        _ ≤ Real.exp (-slope * L - t) * Real.exp ((slope - 3) * z) *
            ((Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L * z / t)) :=
          mul_le_mul_of_nonneg_left (killed_density_le ht' hL hz.le) (by positivity)
        _ ≤ Real.exp (-slope * L - t) * Real.exp (-z) *
            ((Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L * z / t)) := by
          gcongr
        _ = A * (z * Real.exp (-z)) := by dsimp [A]; ring
    _ ≤ ENNReal.ofReal A * 1 := mul_le_mul_right lintegral_x_exp_neg _
    _ = _ := mul_one _

end CriticalFK.P05.Boundary
