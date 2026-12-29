import CriticalFK.F03FullPlaneBound

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma punctured_norm_tendsto :
    Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [norm_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0)).norm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr hz

lemma punctured_radialLog_tendsto : Tendsto radialLog (𝓝[≠] (0 : ℂ)) atTop := by
  have h := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp punctured_norm_tendsto)
  change Tendsto (fun z : ℂ => Real.log (1 / ‖z‖)) (𝓝[≠] 0) atTop
  simpa only [Function.comp_def, one_div, Real.log_inv] using h

lemma punctured_bounded_div_radialLog {C : ℝ} {f : ℂ → ℂ}
    (hb : ∀ᶠ z in 𝓝[≠] 0, ‖f z‖ ≤ C) :
    Tendsto (fun z => f z / (radialLog z : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have hbound : ∀ᶠ z in 𝓝[≠] 0, ‖f z / (radialLog z : ℂ)‖ ≤ C * (radialLog z)⁻¹ := by
    filter_upwards [hb, punctured_radialLog_tendsto.eventually_gt_atTop 0] with z hz hpos
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hz hpos.le
  apply squeeze_zero_norm' hbound
  simpa only [mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp punctured_radialLog_tendsto).const_mul C

lemma complexJminus_full_plane_radial_log_limit :
    Tendsto (fun z => complexJminus z / (radialLog z : ℂ)) (𝓝[≠] 0)
      (𝓝 (1 / (π : ℂ))) := by
  have hd := punctured_bounded_div_radialLog complexJminus_full_plane_radial_difference_bounded
  have hr := complexJminus_positive_log_limit.comp punctured_norm_tendsto
  change Tendsto (fun z => complexJminus (‖z‖ : ℂ) / (radialLog z : ℂ))
    (𝓝[≠] 0) (𝓝 (1 / (π : ℂ))) at hr
  have h := hd.add hr
  have he : (fun z : ℂ => (complexJminus z - complexJminus (‖z‖ : ℂ)) / (radialLog z : ℂ) +
      complexJminus (‖z‖ : ℂ) / (radialLog z : ℂ)) =
      (fun z => complexJminus z / (radialLog z : ℂ)) := by funext z; ring
  simpa only [he, zero_add] using h

lemma complex_log_punctured_radial_ratio_tendsto :
    Tendsto (fun z => Complex.log (1 / z) / (radialLog z : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
  have h := punctured_bounded_div_radialLog (Eventually.of_forall log_reciprocal_radial_bound)
  have he : (fun z => (Complex.log (1 / z) - (radialLog z : ℂ)) / (radialLog z : ℂ)) =ᶠ[𝓝[≠] 0]
      (fun z => Complex.log (1 / z) / (radialLog z : ℂ) - 1) := by
    filter_upwards [punctured_radialLog_tendsto.eventually_gt_atTop 0] with z hz
    rw [sub_div, div_self (Complex.ofReal_ne_zero.mpr hz.ne')]
  have h' := (h.congr' he).add_const 1
  simpa only [zero_add, sub_add_cancel] using h'

lemma deltaOfSigma_full_plane_radial_ratio_tendsto :
    Tendsto (fun z => deltaOfSigma z / (z * (radialLog z : ℂ) ^ 2))
      (𝓝[≠] 0) (𝓝 (1 / 4)) := by
  have hp : Tendsto complexJplus (𝓝[≠] 0) (𝓝 (2 / (π : ℂ))) :=
    complexJplus_tendsto_zero.mono_left nhdsWithin_le_nhds
  have h := (complexJminus_full_plane_radial_log_limit.div hp
    (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))).pow 2
  have he : (fun z => (complexJminus z / (radialLog z : ℂ) / complexJplus z) ^ 2)
      =ᶠ[𝓝[≠] 0] (fun z => deltaOfSigma z / (z * (radialLog z : ℂ) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    dsimp [deltaOfSigma]
    field_simp [hz0]
  have hv : ((1 / (π : ℂ)) / (2 / (π : ℂ))) ^ 2 = 1 / 4 := by
    field_simp
    norm_num
  simpa only [hv] using h.congr' he

end CriticalFK.F03
