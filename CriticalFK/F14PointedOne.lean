import CriticalFK.F14ActivityLimits
import CriticalFK.F14ActivitySeries

namespace CriticalFK.F14
open Real Filter Set
open scoped Topology ENNReal

lemma criticalF_one : criticalF 1 = 1 - π ^ 2 / 12 := by
  rw [criticalF_eq_spectral]
  change F10.spectralMoment (π / 2) 1 = _
  rw [P75.spectralMoment_one (by positivity)]
  ring

lemma activity_param_mem {q : ℝ} (hq : F03.cStar < q) : 8 / q ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have hc : 0 < F03.cStar := by unfold F03.cStar; positivity
  have hq0 := hc.trans hq
  have hc2 : F03.cStar ^ 2 = 8 := sq_sqrt (by norm_num)
  refine ⟨by positivity, (div_lt_one (sq_pos_of_pos hq0)).mpr ?_⟩
  nlinarith

lemma activity_param_hasDerivAt {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (fun c : ℝ => 8 / c ^ 2) (-16 / q ^ 3) q := by
  have h := (hasDerivAt_const q (8 : ℝ)).div (hasDerivAt_pow 2 q) (pow_ne_zero _ hq)
  convert! h using 1 <;> norm_num <;> field_simp <;> ring

lemma activity_derivative_identity {q : ℝ} (hq : F03.cStar < q) :
    1 + (q / F03.moment (activityA q) (activityB q) (-1) -
      F03.moment (activityA q) (activityB q) 2) / 4 =
    activitySeries 1 (8 / q ^ 2) - (16 / q ^ 2) * activityDerivative 1 (8 / q ^ 2) := by
  have hc0 : 0 < F03.cStar := by unfold F03.cStar; positivity
  have hq0 := hc0.trans hq
  have hd := (activitySeries_hasDerivAt 1 (activity_param_mem hq)).comp q
    (activity_param_hasDerivAt hq0.ne')
  have hh := (hasDerivAt_id q).mul hd
  have he : (fun c => F03.diskMoment (activityA c) (activityB c) c 1) =ᶠ[𝓝 q]
      (fun c => c * activitySeries 1 (8 / c ^ 2)) := by
    filter_upwards [Ioi_mem_nhds hq] with c hc
    rw [activitySeries_eq (activity_param_mem hc).1.le, activityReal_moment hc, pow_one]
    exact (mul_div_cancel₀ _ (hc0.trans hc).ne').symm
  have hn := (activityMoment_one_hasDerivAt hq).unique (hh.congr_of_eventuallyEq he)
  rw [hn]
  dsimp only [id_eq, Function.comp_def]
  field_simp
  <;> ring

noncomputable def activityApproach (n : ℕ) : ℝ := F03.cStar + 1 / ((n : ℝ) + 1)

lemma activityApproach_gt (n : ℕ) : F03.cStar < activityApproach n := by
  unfold activityApproach
  exact lt_add_of_pos_right _ (by positivity)

lemma activityApproach_tendsto : Tendsto activityApproach atTop (𝓝 F03.cStar) := by
  unfold activityApproach
  simpa only [add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).const_add F03.cStar

lemma activityApproach_parameter_tendsto :
    Tendsto (fun n => 8 / activityApproach n ^ 2) atTop (𝓝 (1 : ℝ)) := by
  have hc : F03.cStar ^ 2 = 8 := sq_sqrt (by norm_num)
  have hh := (tendsto_const_nhds (x := (8 : ℝ))).div (activityApproach_tendsto.pow 2)
    (by rw [hc]; norm_num : F03.cStar ^ 2 ≠ 0)
  simp only [hc, div_self (by norm_num : (8 : ℝ) ≠ 0)] at hh
  exact hh

/-- The exact perimeter-one pointed mass, obtained from the subcritical derivative. -/
theorem codeCoeff_pointed_one : (∑' d, codeCoeff 1 d * (d.nodes + 1 : ℕ)) = 1 := by
  have hc : F03.cStar ^ 2 = 8 := sq_sqrt (by norm_num)
  have hb : ∀ᶠ n in atTop, 8 / activityApproach n ^ 2 ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n => ⟨(activity_param_mem (activityApproach_gt n)).1.le,
      (activity_param_mem (activityApproach_gt n)).2.le⟩
  have hf := activitySeries_tendsto 1 activityApproach_parameter_tendsto hb
  have hd := activityDerivative_tendsto 1 activityApproach_parameter_tendsto hb
  have hfac : Tendsto (fun n => (16 : ℝ) / activityApproach n ^ 2) atTop (𝓝 2) := by
    have hh := (tendsto_const_nhds (x := (16 : ℝ))).div (activityApproach_tendsto.pow 2)
      (by rw [hc]; norm_num : F03.cStar ^ 2 ≠ 0)
    simp only [hc, show (16 : ℝ) / 8 = 2 by norm_num] at hh
    exact hh
  have hr := hf.sub (hfac.mul hd)
  have hl := activityMoment_derivative_limit activityApproach_gt activityApproach_tendsto
  have he := tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n =>
    (activity_derivative_identity (activityApproach_gt n)).symm))
  have hreal : (∑' d, codeCoeff 1 d * (d.nodes + 1 : ℕ)).toReal = 1 := by
    rw [codeCoeff_pointed_toReal, criticalF_one]
    rw [criticalF_one] at he
    linarith
  rw [← ENNReal.ofReal_toReal (codeCoeff_pointed_finite 1), hreal]
  norm_num

end CriticalFK.F14
