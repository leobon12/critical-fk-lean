import CriticalFK.F03InverseEstimates
import CriticalFK.F03EllipticQ

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma singularInverse_full_slit_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto singularInverse (sectorFilter ε) (sectorFilter 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨(singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds,
    (singularInverse_eventually_spec hε hεπ).mono fun _ h => slitPlane_mem_slitSector_zero h.mem_slit⟩

lemma inverse_Jplus_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => complexJplus (singularInverse z)) (sectorFilter ε) (𝓝 (2 / (π : ℂ))) :=
  complexJplus_tendsto_zero.comp
    ((singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds)

lemma inverse_Jminus_log_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => complexJminus (singularInverse z) / (radialLog z : ℂ))
      (sectorFilter ε) (𝓝 (1 / (π : ℂ))) := by
  have h := (complexJminus_full_plane_radial_log_limit.comp
    (singularInverse_punctured_tendsto hε hεπ)).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (singularInverse_radialLog_ratio hε hεπ))
  have he : (fun z => complexJminus (singularInverse z) / (radialLog (singularInverse z) : ℂ) *
      ((radialLog (singularInverse z) / radialLog z : ℝ) : ℂ)) =ᶠ[sectorFilter ε]
      (fun z => complexJminus (singularInverse z) / (radialLog z : ℂ)) := by
    filter_upwards [(punctured_radialLog_tendsto.comp
      (singularInverse_punctured_tendsto hε hεπ)).eventually_gt_atTop 0] with z hz
    dsimp only [Function.comp_def] at hz
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  simpa only [Complex.ofReal_one, mul_one] using h.congr' he

lemma inverse_Jplus_div_log_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => complexJplus (singularInverse z) / (radialLog z : ℂ))
      (sectorFilter ε) (𝓝 0) := by
  have h := (inverse_Jplus_limit hε hεπ).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (inv_radialLog_tendsto ε))
  simpa only [Complex.ofReal_inv, Function.comp_def, Complex.ofReal_zero, mul_zero,
    ← div_eq_mul_inv] using h

lemma inverse_Jplus_deriv_div_log_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => deriv complexJplus (singularInverse z) / (radialLog z : ℂ))
      (sectorFilter ε) (𝓝 (1 / (2 * (π : ℂ)))) := by
  have hs := (singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds
  have h := ((inverse_Jminus_log_limit hε hεπ).sub (inverse_Jplus_div_log_limit hε hεπ)).div
    (((tendsto_const_nhds (x := (1 : ℂ))).sub hs).const_mul 2) (by norm_num)
  have he : (fun z => (complexJminus (singularInverse z) / (radialLog z : ℂ) -
      complexJplus (singularInverse z) / (radialLog z : ℂ)) / (2 * (1 - singularInverse z)))
      =ᶠ[sectorFilter ε] (fun z => deriv complexJplus (singularInverse z) / (radialLog z : ℂ)) := by
    filter_upwards [singularInverse_eventually_spec hε hεπ,
      hs.eventually (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 1))] with z hz h1
    rw [complexJplus_deriv_eq hz.mem_slit h1]
    ring
  convert! h.congr' he using 1
  congr 1
  field_simp
  ring

lemma inverse_sigma_Jminus_deriv_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => singularInverse z * deriv complexJminus (singularInverse z))
      (sectorFilter ε) (𝓝 (-1 / (π : ℂ))) := by
  have hs := (singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds
  have hsm := sigma_complexJminus_tendsto_full.comp (singularInverse_full_slit_tendsto hε hεπ)
  have h := (hsm.sub (inverse_Jplus_limit hε hεπ)).div
    (((tendsto_const_nhds (x := (1 : ℂ))).sub hs).const_mul 2) (by norm_num)
  have he : (fun z => (singularInverse z * complexJminus (singularInverse z) -
      complexJplus (singularInverse z)) / (2 * (1 - singularInverse z))) =ᶠ[sectorFilter ε]
      (fun z => singularInverse z * deriv complexJminus (singularInverse z)) := by
    filter_upwards [singularInverse_eventually_spec hε hεπ,
      hs.eventually (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 1))] with z hz h1
    rw [complexJminus_deriv_eq hz.mem_slit h1]
    field_simp [Complex.slitPlane_ne_zero hz.mem_slit]
  convert! h.congr' he using 1
  congr 1
  field_simp
  ring

lemma singularInverse_scaled_value {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => singularInverse z * (radialLog z : ℂ)^2 / z)
      (sectorFilter ε) (𝓝 4) := by
  have h := (singularInverse_radial_ratio hε hεπ).const_mul 4
  convert! h using 1
  · funext z
    unfold inverseCenter
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · norm_num

lemma singularInverse_logarithmic_derivative {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => z * deriv singularInverse z / singularInverse z)
      (sectorFilter ε) (𝓝 1) := by
  have h := (singularInverse_deriv_scaled hε hεπ).div (singularInverse_scaled_value hε hεπ)
    (by norm_num : (4 : ℂ) ≠ 0)
  have he : (fun z => (deriv singularInverse z * (radialLog z : ℂ)^2) /
      (singularInverse z * (radialLog z : ℂ)^2 / z)) =ᶠ[sectorFilter ε]
      (fun z => z * deriv singularInverse z / singularInverse z) := by
    filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz
    field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  simpa only [div_self (by norm_num : (4 : ℂ) ≠ 0)] using h.congr' he

lemma inverse_Jminus_chain_scaled {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => z * (deriv complexJminus (singularInverse z) * deriv singularInverse z))
      (sectorFilter ε) (𝓝 (-1 / (π : ℂ))) := by
  have h := (inverse_sigma_Jminus_deriv_limit hε hεπ).mul
    (singularInverse_logarithmic_derivative hε hεπ)
  have he : (fun z => (singularInverse z * deriv complexJminus (singularInverse z)) *
      (z * deriv singularInverse z / singularInverse z)) =ᶠ[sectorFilter ε]
      (fun z => z * (deriv complexJminus (singularInverse z) * deriv singularInverse z)) := by
    filter_upwards [singularInverse_eventually_spec hε hεπ] with z hz
    field_simp [Complex.slitPlane_ne_zero hz.mem_slit]
  simpa only [mul_one] using h.congr' he

end CriticalFK.F03
