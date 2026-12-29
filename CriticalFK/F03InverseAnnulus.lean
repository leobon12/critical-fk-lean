import CriticalFK.F03InverseCenter

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def inverseAnnulus (z w : ℂ) : Prop :=
  ‖inverseCenter z‖ / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * ‖inverseCenter z‖

lemma radialLog_difference_bound {b w : ℂ} (hb : b ≠ 0)
    (hw : ‖b‖ / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * ‖b‖) :
    |radialLog w - radialLog b| ≤ Real.log 4 := by
  have hbpos := norm_pos_iff.mpr hb
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (div_pos hbpos (by norm_num)) hw.1
  have hlo := Real.log_le_log (div_pos hbpos (by norm_num)) hw.1
  have hhi := Real.log_le_log hwpos hw.2
  rw [Real.log_div (ne_of_gt hbpos) (by norm_num)] at hlo
  rw [Real.log_mul (by norm_num) (ne_of_gt hbpos)] at hhi
  simp only [radialLog, one_div, Real.log_inv]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma annulus_punctured_tendsto {ι : Type*} {l : Filter ι} {d w : ι → ℂ}
    (hd : Tendsto d l (𝓝[≠] 0)) (ha : ∀ᶠ i in l, inverseAnnulus (d i) (w i)) :
    Tendsto w l (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply squeeze_zero_norm'
      (ha.mono fun i hi => hi.2)
    simpa only [norm_zero, mul_zero, Function.comp_def] using
      ((inverseCenter_tendsto.comp hd).norm.const_mul 4)
  · filter_upwards [ha, hd.eventually self_mem_nhdsWithin,
      (punctured_radialLog_tendsto.comp hd).eventually_gt_atTop 0] with i hi hdi hLi
    have hb := norm_pos_iff.mpr (inverseCenter_ne_zero hdi hLi.ne')
    exact norm_pos_iff.mp (lt_of_lt_of_le (div_pos hb (by norm_num)) hi.1)

lemma annulus_radialLog_ratio {ι : Type*} {l : Filter ι} {d w : ι → ℂ}
    (hd : Tendsto d l (𝓝[≠] 0)) (ha : ∀ᶠ i in l, inverseAnnulus (d i) (w i)) :
    Tendsto (fun i => radialLog (w i) / radialLog (d i)) l (𝓝 1) := by
  have hdiff : Tendsto (fun i => (radialLog (w i) - radialLog (inverseCenter (d i))) /
      radialLog (d i)) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => Real.log 4 / radialLog (d i))
    · filter_upwards [ha, hd.eventually self_mem_nhdsWithin,
        (punctured_radialLog_tendsto.comp hd).eventually_gt_atTop 0] with i hi hdi hLi
      dsimp only [Function.comp_def] at hLi
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLi]
      exact div_le_div_of_nonneg_right
        (radialLog_difference_bound (inverseCenter_ne_zero hdi hLi.ne') hi) hLi.le
    · simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        ((tendsto_inv_atTop_zero.comp punctured_radialLog_tendsto).comp hd).const_mul (Real.log 4)
  have h := hdiff.add (radialLog_inverseCenter_ratio_tendsto.comp hd)
  convert! h using 1
  · funext i
    dsimp
    ring
  · norm_num

lemma annulus_delta_ratio {ι : Type*} {l : Filter ι} {d w : ι → ℂ}
    (hd : Tendsto d l (𝓝[≠] 0)) (ha : ∀ᶠ i in l, inverseAnnulus (d i) (w i)) :
    Tendsto (fun i => deltaOfSigma (w i) / (w i * (radialLog (d i) : ℂ)^2)) l
      (𝓝 (1 / 4)) := by
  have hw := annulus_punctured_tendsto hd ha
  have hL := Complex.continuous_ofReal.continuousAt.tendsto.comp (annulus_radialLog_ratio hd ha)
  have h := (deltaOfSigma_full_plane_radial_ratio_tendsto.comp hw).mul (hL.pow 2)
  have he : (fun i => deltaOfSigma (w i) / (w i * (radialLog (w i) : ℂ)^2) *
      ((radialLog (w i) / radialLog (d i) : ℝ) : ℂ)^2) =ᶠ[l]
      (fun i => deltaOfSigma (w i) / (w i * (radialLog (d i) : ℂ)^2)) := by
    filter_upwards [(punctured_radialLog_tendsto.comp hw).eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_def] at hi
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hi.ne']
  simpa only [Function.comp_def, Complex.ofReal_one, one_pow, mul_one] using h.congr' he

lemma annulus_deriv_ratio {ι : Type*} {l : Filter ι} {d w : ι → ℂ}
    (hd : Tendsto d l (𝓝[≠] 0)) (ha : ∀ᶠ i in l, inverseAnnulus (d i) (w i))
    (hs : ∀ᶠ i in l, w i ∈ Complex.slitPlane) :
    Tendsto (fun i => deriv deltaOfSigma (w i) / (radialLog (d i) : ℂ)^2) l
      (𝓝 (1 / 4)) := by
  have hw := annulus_punctured_tendsto hd ha
  have hws : Tendsto w l (sectorFilter 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hw.mono_right nhdsWithin_le_nhds, hs.mono fun i hi => slitPlane_mem_slitSector_zero hi⟩
  have hL := Complex.continuous_ofReal.continuousAt.tendsto.comp (annulus_radialLog_ratio hd ha)
  have h := (deltaOfSigma_deriv_full_radial_ratio_tendsto.comp hws).mul (hL.pow 2)
  have he : (fun i => deriv deltaOfSigma (w i) / (radialLog (w i) : ℂ)^2 *
      ((radialLog (w i) / radialLog (d i) : ℝ) : ℂ)^2) =ᶠ[l]
      (fun i => deriv deltaOfSigma (w i) / (radialLog (d i) : ℂ)^2) := by
    filter_upwards [(punctured_radialLog_tendsto.comp hw).eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_def] at hi
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hi.ne']
  simpa only [Function.comp_def, Complex.ofReal_one, one_pow, mul_one] using h.congr' he

end CriticalFK.F03
