import CriticalFK.F03EllipticCrudeBound
import CriticalFK.F03EllipticODESecond

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma sigma_complexJminus_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun σ => σ * complexJminus σ) (sectorFilter ε) (𝓝 0) := by
  have hσ : Tendsto (fun σ : ℂ => σ) (sectorFilter ε) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ σ in sectorFilter ε, ‖σ‖ < 1 :=
    hσ.norm.eventually (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  have hbound : ∀ᶠ σ in sectorFilter ε,
      ‖σ * complexJminus σ‖ ≤ sqrt ‖σ‖ / sqrt (sectorConstant ε) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with σ hs hb
    exact norm_sigma_mul_complexJminus_le hε hεπ hs hb.le
  apply squeeze_zero_norm' hbound
  simpa only [norm_zero, sqrt_zero, zero_div] using hσ.norm.sqrt.div_const (sqrt (sectorConstant ε))

/-- The derivative equivalent follows directly from the elliptic differential equation. -/
lemma sigma_complexJminus_deriv_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun σ => σ * deriv complexJminus σ) (sectorFilter ε) (𝓝 (-1 / (π : ℂ))) := by
  have hσ : Tendsto (fun σ : ℂ => σ) (sectorFilter ε) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun σ : ℂ => 2 * (1 - σ)) (sectorFilter ε) (𝓝 2) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ))
      (sectorFilter ε) (𝓝 1)).sub hσ).const_mul (2 : ℂ)
  have hlim := ((sigma_complexJminus_tendsto hε hεπ).sub (complexJplus_sector_limit ε)).div hden
    (by norm_num : (2 : ℂ) ≠ 0)
  have he : (fun σ => (σ * complexJminus σ - complexJplus σ) / (2 * (1 - σ))) =ᶠ[sectorFilter ε]
      (fun σ => σ * deriv complexJminus σ) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with σ hs hne
    symm
    apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne.symm))).mpr
    calc
      _ = 2 * σ * (1 - σ) * deriv complexJminus σ := by ring
      _ = _ := complexJminus_ode (slitSector_subset_slitPlane hε hs)
  have h := hlim.congr' he
  have hv : ((0 : ℂ) - 2 / (π : ℂ)) / 2 = -1 / (π : ℂ) := by ring
  simpa only [hv] using h

lemma complexJminus_deriv_sector_equivalent :
    SectorEquivalent (deriv complexJminus) (fun σ => -1 / ((π : ℂ) * σ)) := by
  intro ε hε hεπ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hn : ∀ᶠ σ : ℂ in sectorFilter ε, -1 / ((π : ℂ) * σ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with σ hs
    exact div_ne_zero (by norm_num) (mul_ne_zero hπ hs.1)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  change Tendsto (fun σ => deriv complexJminus σ / (-1 / ((π : ℂ) * σ))) (sectorFilter ε) (𝓝 1)
  have h := (sigma_complexJminus_deriv_tendsto hε hεπ).const_mul (-(π : ℂ))
  have he : (fun σ : ℂ => -(π : ℂ) * (σ * deriv complexJminus σ)) =
      (fun σ : ℂ => deriv complexJminus σ / (-1 / ((π : ℂ) * σ))) := by
    funext σ
    simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, inv_one, inv_inv]
    ring
  rw [he] at h
  have hv : -(π : ℂ) * (-1 / (π : ℂ)) = 1 := by field_simp
  simpa only [hv] using h

end CriticalFK.F03
