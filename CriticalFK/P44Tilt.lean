import CriticalFK.P44TiltNormalize

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

def U2_3_Tilt_real : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (p : ℕ → ℝ),
    (∀ n, Measurable (X n) ∧ ∀ᵐ ω ∂P, 0 < X n ω) →
    Measurable Y → (∀ᵐ ω ∂P, 0 < Y ω) →
    TendstoInMeasure P X atTop Y → (∀ n, 0 ≤ p n) → Tendsto p atTop (𝓝 0) →
    (∃ (s : ℝ), 0 < s ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      ∫⁻ ω, ENNReal.ofReal (X n ω ^ s) ∂P ≤ C) →
    Tendsto (fun n => ∫ ω, |X n ω ^ p n - 1| ∂P) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, Integrable (fun ω => X n ω ^ p n) P ∧
      0 < ∫ ω, X n ω ^ p n ∂P ∧ IsProbabilityMeasure (powerBias P (X n) (p n))) ∧
    Tendsto (fun n => ∫ ω, |X n ω ^ p n / (∫ x, X n x ^ p n ∂P) - 1| ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n => variationDistance (powerBias P (X n) (p n)) P) atTop (𝓝 0)


/-- Vanishing nonnegative powers converge in L¹, including their normalized
probability densities. No cylinder or tail hypothesis is needed. -/
theorem U2_3_Tilt_real_of : U2_3_Tilt_real := by
  intro Ω m P hP X Y p hX _hYm hY hlim hp hp0 hM
  let := hP
  obtain ⟨s, hs, C, hC, hM⟩ := hM
  obtain ⟨hraw, hint⟩ := power_error_tendsto P X Y p hX hY hlim hp hp0 (s := s) hs hC hM
  have hpos : ∀ᶠ n in atTop, 0 < ∫ ω, X n ω ^ p n ∂P := hint.mono fun n hi =>
    mean_pos hi ((hX n).2.mono fun ω h => Real.rpow_pos_of_pos h _)
  have hmean : Tendsto (fun n => ∫ ω, X n ω ^ p n ∂P) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hint.mono fun n hi => mean_error_le hi) hraw
  have hnorm : Tendsto (fun n => ∫ ω,
      |X n ω ^ p n / (∫ x, X n x ^ p n ∂P) - 1| ∂P) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => 2 * (∫ ω, |X n ω ^ p n - 1| ∂P) /
        (∫ x, X n x ^ p n ∂P)) atTop (𝓝 0) := by
      convert (hraw.const_mul 2).div hmean (by norm_num : (1 : ℝ) ≠ 0) using 1 <;> first | rfl | norm_num
    apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) _ hu
    filter_upwards [hint, hpos] with n hi hc
    exact normalized_error_le hi hc
  refine ⟨hraw, ?_, hnorm, ?_⟩
  · filter_upwards [hint, hpos] with n hi hc
    exact ⟨hi, hc, powerBias_probability hi (hX n).2⟩
  · have hu : Tendsto (fun n => ENNReal.ofReal (∫ ω,
        |X n ω ^ p n / (∫ x, X n x ^ p n ∂P) - 1| ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hint, hpos] with n hi hc
    rw [powerBias_eq hi (hX n).2]
    exact variation_withDensity_le (hi.div_const _)
      ((hX n).2.mono fun ω h => (div_pos (Real.rpow_pos_of_pos h _) hc).le)

/-- The statement of the skeleton. -/
theorem U2_3_Tilt_of : S01.U2_3_Tilt := U2_3_Tilt_real_of

end CriticalFK.P44
