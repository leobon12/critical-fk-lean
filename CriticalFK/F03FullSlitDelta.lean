import CriticalFK.F03FullSlitLog
import CriticalFK.F03DeltaDerivative

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma slitSector_zero_subset_slitPlane {z : ℂ} (hz : z ∈ slitSector 0) :
    z ∈ Complex.slitPlane := by
  obtain ⟨ε, hε, hzε⟩ := slitSector_zero_refinement hz
  exact slitSector_subset_slitPlane hε hzε

lemma deltaOfSigma_full_radial_ratio_tendsto :
    Tendsto (fun z => deltaOfSigma z / (z * (radialLog z : ℂ) ^ 2))
      (sectorFilter 0) (𝓝 (1 / 4)) := by
  have h := ((complexJminus_full_radial_log_limit).div
    (complexJplus_sector_limit 0)
    (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))).pow 2
  have he : (fun z => (complexJminus z / (radialLog z : ℂ) / complexJplus z) ^ 2)
      =ᶠ[sectorFilter 0] (fun z => deltaOfSigma z / (z * (radialLog z : ℂ) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp [deltaOfSigma]
    field_simp [hz.1]
  have hv : ((1 / (π : ℂ)) / (2 / (π : ℂ))) ^ 2 = 1 / 4 := by
    field_simp
    norm_num
  simpa only [hv] using h.congr' he

lemma deltaOfSigma_deriv_full_radial_ratio_tendsto :
    Tendsto (fun z => deriv deltaOfSigma z / (radialLog z : ℂ) ^ 2)
      (sectorFilter 0) (𝓝 (1 / 4)) := by
  have hid : Tendsto (fun z : ℂ => z) (sectorFilter 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := complexJplus_sector_limit 0
  have hm := complexJminus_full_radial_log_limit
  have h := ((hm.mul (hp.sub (sigma_complexJminus_tendsto_full))).mul
      (hm.sub (complexJplus_div_radialLog_tendsto 0))).div
    (((tendsto_const_nhds (x := (1 : ℂ))).sub hid).mul (hp.pow 3))
    (by simpa using (pow_ne_zero 3
      (div_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr pi_ne_zero))))
  have he : (fun z => (complexJminus z / (radialLog z : ℂ) *
      (complexJplus z - z * complexJminus z) *
      (complexJminus z / (radialLog z : ℂ) - complexJplus z / (radialLog z : ℂ))) /
      ((1 - z) * complexJplus z ^ 3)) =ᶠ[sectorFilter 0]
      (fun z => deriv deltaOfSigma z / (radialLog z : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, complexJplus_eventually_ne_zero 0,
      (eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with z hz hp h1
    rw [deltaOfSigma_deriv (slitSector_zero_subset_slitPlane hz) h1 hp]
    ring
  have hv : ((1 / (π : ℂ) * (2 / (π : ℂ) - 0) * (1 / (π : ℂ) - 0)) /
      ((1 - 0) * (2 / (π : ℂ)) ^ 3)) = 1 / 4 := by
    field_simp
    ring
  simpa only [hv] using h.congr' he

end CriticalFK.F03
