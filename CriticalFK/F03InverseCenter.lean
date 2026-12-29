import CriticalFK.F03FullPlaneLog
import CriticalFK.F03FullSlitDelta

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def inverseCenter (z : ℂ) : ℂ := 4 * z / (radialLog z : ℂ) ^ 2

def logarithmicCenter (z : ℂ) : ℂ := 4 * z / Complex.log (1 / z) ^ 2

lemma inverseCenter_eq (z : ℂ) :
    inverseCenter z = ((4 / radialLog z ^ 2 : ℝ) : ℂ) * z := by
  push_cast
  unfold inverseCenter
  ring

lemma inverseCenter_norm (z : ℂ) :
    ‖inverseCenter z‖ = 4 * ‖z‖ / radialLog z ^ 2 := by
  simp [inverseCenter, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

lemma inverseCenter_ne_zero {z : ℂ} (hz : z ≠ 0) (hL : radialLog z ≠ 0) :
    inverseCenter z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (by norm_num) hz)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL))

lemma inverseCenter_sector {z : ℂ} {ε : ℝ} (hz : z ∈ slitSector ε)
    (hL : radialLog z ≠ 0) : inverseCenter z ∈ slitSector ε := by
  refine ⟨inverseCenter_ne_zero hz.1 hL, ?_⟩
  rw [inverseCenter_eq, Complex.arg_real_mul _ (div_pos (by norm_num) (sq_pos_of_ne_zero hL))]
  exact hz.2

lemma inverseCenter_tendsto : Tendsto inverseCenter (𝓝[≠] 0) (𝓝 0) := by
  have hL := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp punctured_radialLog_tendsto)
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hz.const_mul 4).mul (hL.pow 2)
  change Tendsto (fun z : ℂ => 4 * z / (radialLog z : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0)
  simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero,
    Complex.ofReal_inv, inv_pow, ← div_eq_mul_inv, zero_mul, inverseCenter] using h

lemma inverseCenter_punctured_tendsto : Tendsto inverseCenter (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨inverseCenter_tendsto, ?_⟩
  filter_upwards [self_mem_nhdsWithin, punctured_radialLog_tendsto.eventually_gt_atTop 0]
    with z hz hL
  exact inverseCenter_ne_zero hz hL.ne'

lemma radialLog_inverseCenter {z : ℂ} (hz : z ≠ 0) (hL : 0 < radialLog z) :
    radialLog (inverseCenter z) = radialLog z + 2 * Real.log (radialLog z) - Real.log 4 := by
  rw [radialLog, one_div, Real.log_inv, inverseCenter_norm,
    Real.log_div (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hz)) (pow_ne_zero 2 hL.ne'),
    Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr hz), Real.log_pow]
  simp only [radialLog, one_div, Real.log_inv]
  ring

lemma radialLog_inverseCenter_ratio_tendsto :
    Tendsto (fun z => radialLog (inverseCenter z) / radialLog z) (𝓝[≠] 0) (𝓝 1) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    punctured_radialLog_tendsto
  have hinv := (tendsto_inv_atTop_zero.comp punctured_radialLog_tendsto).const_mul (Real.log 4)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.const_mul 2)).sub hinv
  have he : (fun z => 1 + 2 * (Real.log (radialLog z) / radialLog z) -
      Real.log 4 * (radialLog z)⁻¹) =ᶠ[𝓝[≠] 0]
      (fun z => radialLog (inverseCenter z) / radialLog z) := by
    filter_upwards [self_mem_nhdsWithin, punctured_radialLog_tendsto.eventually_gt_atTop 0]
      with z hz hL
    rw [radialLog_inverseCenter hz hL]
    field_simp
  simpa only [mul_zero, add_zero, sub_zero, Function.comp_def, id_eq] using h.congr' he

lemma delta_inverseCenter_ratio_tendsto :
    Tendsto (fun z => deltaOfSigma (inverseCenter z) / z) (𝓝[≠] 0) (𝓝 1) := by
  have hD := deltaOfSigma_full_plane_radial_ratio_tendsto.comp inverseCenter_punctured_tendsto
  have hL := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    radialLog_inverseCenter_ratio_tendsto).pow 2
  have h := (hD.mul hL).const_mul 4
  have he : (fun z => 4 * (deltaOfSigma (inverseCenter z) /
      (inverseCenter z * (radialLog (inverseCenter z) : ℂ) ^ 2) *
      ((radialLog (inverseCenter z) / radialLog z : ℝ) : ℂ) ^ 2)) =ᶠ[𝓝[≠] 0]
      (fun z => deltaOfSigma (inverseCenter z) / z) := by
    filter_upwards [self_mem_nhdsWithin, punctured_radialLog_tendsto.eventually_gt_atTop 0,
      (punctured_radialLog_tendsto.comp inverseCenter_punctured_tendsto).eventually_gt_atTop 0]
      with z hz hL hLb
    have hz0 : z ≠ 0 := hz
    dsimp [inverseCenter] at hLb ⊢
    push_cast
    field_simp [hz0, Complex.ofReal_ne_zero.mpr hL.ne', Complex.ofReal_ne_zero.mpr hLb.ne']
  simpa only [Function.comp_def, Complex.ofReal_one, one_pow, mul_one,
    show (4 : ℂ) * (1 / 4) = 1 by norm_num] using h.congr' he

lemma logarithmicCenter_ratio_tendsto :
    Tendsto (fun z => logarithmicCenter z / inverseCenter z) (𝓝[≠] 0) (𝓝 1) := by
  have h := complex_log_punctured_radial_ratio_tendsto.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  have he : (fun z => (Complex.log (1 / z) / (radialLog z : ℂ))⁻¹ ^ 2) =ᶠ[𝓝[≠] 0]
      (fun z => logarithmicCenter z / inverseCenter z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    dsimp [logarithmicCenter, inverseCenter]
    field_simp [hz0]
  simpa only [inv_one, one_pow] using (h.pow 2).congr' he

end CriticalFK.F03
