import CriticalFK.F03EllipticEstimates

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- The derivative of the endpoint parameter map, before using the elliptic ODEs. -/
lemma deltaOfSigma_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hp : complexJplus z ≠ 0) :
    HasDerivAt deltaOfSigma
      ((complexJminus z / complexJplus z) ^ 2 + z *
        (2 * (complexJminus z / complexJplus z) *
          ((deriv complexJminus z * complexJplus z -
            complexJminus z * deriv complexJplus z) / complexJplus z ^ 2))) z := by
  have hm := (complexJminus_hasDerivAt hz).differentiableAt.hasDerivAt
  have hq := (complexJplus_hasDerivAt hz).differentiableAt.hasDerivAt
  convert! (hasDerivAt_id z).mul ((hm.div hq hp).fun_pow 2) using 1 <;>
    norm_num [deltaOfSigma, Pi.div_apply]

/-- Factored derivative; all three factors in the numerator are positive on `(0,1)`. -/
lemma deltaOfSigma_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (h1 : z ≠ 1) (hp : complexJplus z ≠ 0) :
    deriv deltaOfSigma z = complexJminus z * (complexJplus z - z * complexJminus z) *
      (complexJminus z - complexJplus z) / ((1 - z) * complexJplus z ^ 3) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hd : 2 * z * (1 - z) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) (sub_ne_zero.mpr h1.symm)
  have hd' : 2 * (1 - z) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1.symm)
  have hm : deriv complexJminus z =
      (z * complexJminus z - complexJplus z) / (2 * z * (1 - z)) := by
    apply (eq_div_iff hd).mpr
    rw [mul_comm]
    exact complexJminus_ode hz
  have hq : deriv complexJplus z =
      (complexJminus z - complexJplus z) / (2 * (1 - z)) := by
    apply (eq_div_iff hd').mpr
    rw [mul_comm]
    exact complexJplus_ode hz
  rw [(deltaOfSigma_hasDerivAt hz hp).deriv, hm, hq]
  field_simp
  ring

lemma complexJplus_eventually_ne_zero (ε : ℝ) :
    ∀ᶠ z in sectorFilter ε, complexJplus z ≠ 0 :=
  (complexJplus_sector_limit ε).eventually_ne
    (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))

lemma deltaOfSigma_radial_ratio_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => deltaOfSigma z / (z * (radialLog z : ℂ) ^ 2))
      (sectorFilter ε) (𝓝 (1 / 4)) := by
  have h := ((complexJminus_radial_log_limit hε hεπ).div
    (complexJplus_sector_limit ε)
    (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))).pow 2
  have he : (fun z => (complexJminus z / (radialLog z : ℂ) / complexJplus z) ^ 2)
      =ᶠ[sectorFilter ε] (fun z => deltaOfSigma z / (z * (radialLog z : ℂ) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp [deltaOfSigma]
    field_simp [hz.1]
  have hv : ((1 / (π : ℂ)) / (2 / (π : ℂ))) ^ 2 = 1 / 4 := by
    field_simp
    norm_num
  simpa only [hv] using h.congr' he

lemma deltaOfSigma_deriv_radial_ratio_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => deriv deltaOfSigma z / (radialLog z : ℂ) ^ 2)
      (sectorFilter ε) (𝓝 (1 / 4)) := by
  have hid : Tendsto (fun z : ℂ => z) (sectorFilter ε) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := complexJplus_sector_limit ε
  have hm := complexJminus_radial_log_limit hε hεπ
  have h := ((hm.mul (hp.sub (sigma_complexJminus_tendsto hε hεπ))).mul
      (hm.sub (complexJplus_div_radialLog_tendsto ε))).div
    (((tendsto_const_nhds (x := (1 : ℂ))).sub hid).mul (hp.pow 3))
    (by simpa using (pow_ne_zero 3
      (div_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr pi_ne_zero))))
  have he : (fun z => (complexJminus z / (radialLog z : ℂ) *
      (complexJplus z - z * complexJminus z) *
      (complexJminus z / (radialLog z : ℂ) - complexJplus z / (radialLog z : ℂ))) /
      ((1 - z) * complexJplus z ^ 3)) =ᶠ[sectorFilter ε]
      (fun z => deriv deltaOfSigma z / (radialLog z : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, complexJplus_eventually_ne_zero ε,
      (eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with z hz hp h1
    rw [deltaOfSigma_deriv (slitSector_subset_slitPlane hε hz) h1 hp]
    ring
  have hv : ((1 / (π : ℂ) * (2 / (π : ℂ) - 0) * (1 / (π : ℂ) - 0)) /
      ((1 - 0) * (2 / (π : ℂ)) ^ 3)) = 1 / 4 := by
    field_simp
    ring
  simpa only [hv] using h.congr' he

end CriticalFK.F03
