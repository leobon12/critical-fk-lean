import CriticalFK.F03EllipticSectorLog

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma complexJplus_div_radialLog_tendsto (ε : ℝ) :
    Tendsto (fun z => complexJplus z / (radialLog z : ℂ)) (sectorFilter ε) (𝓝 0) := by
  have hb := (complexJplus_sector_limit ε).norm.eventually
    (eventually_lt_nhds (lt_add_one ‖(2 / (π : ℂ))‖))
  exact bounded_div_radialLog_tendsto_zero (hb.mono (fun _ h => h.le))

lemma complexJplus_deriv_div_radialLog_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => deriv complexJplus z / (radialLog z : ℂ)) (sectorFilter ε)
      (𝓝 (1 / (2 * (π : ℂ)))) := by
  have hz : Tendsto (fun z : ℂ => z) (sectorFilter ε) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun z : ℂ => 2 * (1 - z)) (sectorFilter ε) (𝓝 2) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ))
      (sectorFilter ε) (𝓝 1)).sub hz).const_mul (2 : ℂ)
  have h := ((complexJminus_radial_log_limit hε hεπ).sub
    (complexJplus_div_radialLog_tendsto ε)).div hden (by norm_num : (2 : ℂ) ≠ 0)
  have he : (fun z => (complexJminus z / (radialLog z : ℂ) -
      complexJplus z / (radialLog z : ℂ)) / (2 * (1 - z))) =ᶠ[sectorFilter ε]
      (fun z => deriv complexJplus z / (radialLog z : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with z hs hne
    have hd : 2 * (1 - z) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne.symm)
    have ho : deriv complexJplus z = (complexJminus z - complexJplus z) / (2 * (1 - z)) := by
      apply (eq_div_iff hd).mpr
      rw [mul_comm]
      exact complexJplus_ode (slitSector_subset_slitPlane hε hs)
    rw [ho]
    simp only [div_eq_mul_inv]
    ring
  have hv : ((1 / (π : ℂ)) - 0) / 2 = 1 / (2 * (π : ℂ)) := by
    simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [hv] using h.congr' he

lemma complexJplus_deriv_bigO {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Asymptotics.IsBigO (sectorFilter ε) (deriv complexJplus)
      (fun σ : ℂ => Real.log (1 / ‖σ‖)) := by
  let C := ‖(1 / (2 * (π : ℂ)))‖ + 1
  have hb := (complexJplus_deriv_div_radialLog_tendsto hε hεπ).norm.eventually
    (eventually_lt_nhds (lt_add_one ‖(1 / (2 * (π : ℂ)))‖))
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hb, (radialLog_tendsto ε).eventually_gt_atTop 0] with z hz hp
  have h : ‖deriv complexJplus z‖ / radialLog z ≤ C := by
    simpa only [C, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] using hz.le
  have h' := (div_le_iff₀ hp).mp h
  change ‖deriv complexJplus z‖ ≤ C * ‖radialLog z‖
  simpa only [Real.norm_eq_abs, abs_of_pos hp] using h'

/-- All four elliptic estimates in the deterministic part of Lemma 3.4. -/
theorem elliptic_sector_estimates :
    (∀ ε : ℝ, 0 < ε → ε < π →
      Tendsto complexJplus (sectorFilter ε) (𝓝 (2 / (π : ℂ)))) ∧
    (∀ ε : ℝ, 0 < ε → ε < π →
      Asymptotics.IsBigO (sectorFilter ε) (deriv complexJplus)
        (fun σ : ℂ => Real.log (1 / ‖σ‖))) ∧
    SectorEquivalent complexJminus (fun σ => Complex.log (1 / σ) / (π : ℂ)) ∧
    SectorEquivalent (deriv complexJminus) (fun σ => -1 / ((π : ℂ) * σ)) := by
  exact ⟨fun ε _ _ => complexJplus_sector_limit ε,
    fun _ hε hεπ => complexJplus_deriv_bigO hε hεπ,
    complexJminus_sector_equivalent, complexJminus_deriv_sector_equivalent⟩

end CriticalFK.F03
