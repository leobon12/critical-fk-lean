import CriticalFK.F03MomentContinuationDerivatives

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma complex_mul_radialLog_sq_tendsto (ε : ℝ) :
    Tendsto (fun z : ℂ => z * (radialLog z : ℂ)^2) (sectorFilter ε) (𝓝 0) := by
  have hr := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_inv_nhdsGT_zero.comp (sector_norm_tendsto ε))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, one_mul, mul_one, add_zero, div_inv_eq_mul, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, radialLog, one_div, mul_comm] using hr

lemma inverseQ_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto inverseQ (sectorFilter ε) (𝓝 ((π : ℂ)^2 / 4)) := by
  have hs := (singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds
  have hp := inverse_Jplus_limit hε hεπ
  have hm := sigma_complexJminus_tendsto_full.comp (singularInverse_full_slit_tendsto hε hεπ)
  have h := ((((tendsto_const_nhds (x := (1 : ℂ))).add hs).mul hp).sub
    (hm.const_mul 2)).div (hp.pow 3)
    (pow_ne_zero 3 (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))
  have he : (fun z => ((1 + singularInverse z) * complexJplus (singularInverse z) -
      2 * (singularInverse z * complexJminus (singularInverse z))) /
      complexJplus (singularInverse z)^3) = inverseQ := by
    funext z
    dsimp [inverseQ, ellipticQ]
    ring
  convert! h using 1
  · exact he.symm
  · field_simp
    ring

lemma inverseV_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto inverseV (sectorFilter ε) (𝓝 0) := by
  have hp := inverse_Jplus_limit hε hεπ
  have hm := inverse_Jminus_log_limit hε hεπ
  have hn : (2 / (π : ℂ)) * (1 / (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  have h := ((hp.mul hm).inv₀ hn).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (inv_radialLog_tendsto ε))
  have he : (fun z => (complexJplus (singularInverse z) *
      (complexJminus (singularInverse z) / (radialLog z : ℂ)))⁻¹ *
      (((radialLog z)⁻¹ : ℝ) : ℂ)) =ᶠ[sectorFilter ε] inverseV := by
    filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz
    dsimp [inverseV]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  simpa only [Complex.ofReal_zero, mul_zero] using h.congr' he

lemma inverseV_deriv_scaled {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => deriv inverseV z * (z * (radialLog z : ℂ)^2))
      (sectorFilter ε) (𝓝 ((π : ℂ)^2 / 2)) := by
  have hp := inverse_Jplus_limit hε hεπ
  have hm := inverse_Jminus_log_limit hε hεπ
  have hid : Tendsto (fun z : ℂ => z) (sectorFilter ε) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hP : (2 / (π : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hπ
  have hM : (1 / (π : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hπ
  have hfirst := (((inverse_Jplus_deriv_div_log_limit hε hεπ).mul
    (singularInverse_deriv_scaled hε hεπ)).mul hid).div ((hp.pow 2).mul hm)
    (mul_ne_zero (pow_ne_zero 2 hP) hM)
  have hsecond := (inverse_Jminus_chain_scaled hε hεπ).div (hp.mul (hm.pow 2))
    (mul_ne_zero hP (pow_ne_zero 2 hM))
  have h := hfirst.neg.sub hsecond
  have he : (fun z => -((deriv complexJplus (singularInverse z) / (radialLog z : ℂ) *
      (deriv singularInverse z * (radialLog z : ℂ)^2) * z) /
      (complexJplus (singularInverse z)^2 * (complexJminus (singularInverse z) / (radialLog z : ℂ)))) -
      (z * (deriv complexJminus (singularInverse z) * deriv singularInverse z)) /
      (complexJplus (singularInverse z) * (complexJminus (singularInverse z) / (radialLog z : ℂ))^2))
      =ᶠ[sectorFilter ε] (fun z => deriv inverseV z * (z * (radialLog z : ℂ)^2)) := by
    filter_upwards [singularInverse_eventually_spec hε hεπ,
      singularInverse_eventually_hasDerivAt hε hεπ, inverse_Jminus_eventually_ne hε hεπ,
      (radialLog_tendsto ε).eventually_gt_atTop 0] with z hr hd hm hL
    rw [(inverseV_hasDerivAt hr hd.differentiableAt hm).deriv]
    field_simp [hr.plus_ne, hm, Complex.ofReal_ne_zero.mpr hL.ne']
    ring
  convert! h.congr' he using 1
  congr 1
  field_simp
  ring

lemma momentSecond_scaled_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => momentSecond z * (z * (radialLog z : ℂ)^2))
      (sectorFilter ε) (𝓝 (4 * (π : ℂ)^2)) := by
  have hid : Tendsto (fun z : ℂ => z) (sectorFilter ε) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden := (tendsto_const_nhds (x := (1 : ℂ))).sub hid
  have hreg := (((tendsto_const_nhds (x := (16 : ℂ))).div (hden.pow 3) (by norm_num)).sub
    (((inverseQ_limit hε hεπ).const_mul 16).div (hden.pow 4) (by norm_num))).add
    (((inverseV_limit hε hεπ).const_mul 32).div (hden.pow 3) (by norm_num))
  have h := (hreg.mul (complex_mul_radialLog_sq_tendsto ε)).add
    (((inverseV_deriv_scaled hε hεπ).const_mul 8).div (hden.pow 2) (by norm_num))
  convert! h using 1
  · funext z
    dsimp [momentSecond]
    ring
  · congr 1
    ring

lemma momentContinuation_second_equivalent :
    SectorEquivalent (deriv (deriv momentContinuation))
      (fun z => 4 * (π : ℂ)^2 / (z * Complex.log (1 / z)^2)) := by
  intro ε hε hεπ
  have hn : ∀ᶠ z in sectorFilter ε, 4 * (π : ℂ)^2 / (z * Complex.log (1 / z)^2) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, sector_log_eventually_ne ε] with z hz hL
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr pi_ne_zero)))
      (mul_ne_zero hz.1 (pow_ne_zero 2 hL))
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  change Tendsto (fun z => deriv (deriv momentContinuation) z /
    (4 * (π : ℂ)^2 / (z * Complex.log (1 / z)^2))) (sectorFilter ε) (𝓝 1)
  have h := ((momentSecond_scaled_limit hε hεπ).mul
    ((complex_log_radial_ratio_tendsto ε).pow 2)).div_const (4 * (π : ℂ)^2)
  have he : (fun z => momentSecond z * (z * (radialLog z : ℂ)^2) *
      (Complex.log (1 / z) / (radialLog z : ℂ))^2 / (4 * (π : ℂ)^2)) =ᶠ[sectorFilter ε]
      (fun z => deriv (deriv momentContinuation) z / (4 * (π : ℂ)^2 / (z * Complex.log (1 / z)^2))) := by
    filter_upwards [momentContinuation_eventually_secondDeriv hε hεπ,
      (radialLog_tendsto ε).eventually_gt_atTop 0] with z hz hL
    rw [hz]
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  convert! h.congr' he using 1
  field_simp

end CriticalFK.F03
