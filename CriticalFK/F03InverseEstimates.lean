import CriticalFK.F03InverseRegularity

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

lemma singularInverse_eventually_annulus {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε, inverseAnnulus z (singularInverse z) := by
  filter_upwards [singularInverse_eventually_spec hε hεπ, logarithmicCenter_eventually_near ε,
    self_mem_nhdsWithin, (radialLog_tendsto ε).eventually_gt_atTop 0] with z hz hc hs hL
  exact logarithmic_ball_annulus (inverseCenter_ne_zero hs.1 hL.ne') hc hz.mem_ball

lemma singularInverse_punctured_tendsto {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto singularInverse (sectorFilter ε) (𝓝[≠] 0) :=
  annulus_punctured_tendsto (tendsto_id.mono_right (sector_punctured_le ε))
    (singularInverse_eventually_annulus hε hεπ)

lemma singularInverse_radial_ratio {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => singularInverse z / inverseCenter z) (sectorFilter ε) (𝓝 1) :=
  annulus_roots_ratio (tendsto_id.mono_right (sector_punctured_le ε))
    (singularInverse_eventually_annulus hε hεπ)
    ((singularInverse_eventually_spec hε hεπ).mono fun _ h => h.map_eq)

lemma singularInverse_radialLog_ratio {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => radialLog (singularInverse z) / radialLog z) (sectorFilter ε) (𝓝 1) :=
  annulus_radialLog_ratio (tendsto_id.mono_right (sector_punctured_le ε))
    (singularInverse_eventually_annulus hε hεπ)

lemma singularInverse_deriv_scaled {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => deriv singularInverse z * (radialLog z : ℂ)^2) (sectorFilter ε) (𝓝 4) := by
  have hd := annulus_deriv_ratio (tendsto_id.mono_right (sector_punctured_le ε))
    (singularInverse_eventually_annulus hε hεπ)
    ((singularInverse_eventually_spec hε hεπ).mono fun _ h => h.mem_slit)
  have h := hd.inv₀ (by norm_num : (1/4 : ℂ) ≠ 0)
  have he : (fun z => (deriv deltaOfSigma (singularInverse z) / (radialLog z : ℂ)^2)⁻¹)
      =ᶠ[sectorFilter ε] (fun z => deriv singularInverse z * (radialLog z : ℂ)^2) := by
    filter_upwards [singularInverse_eventually_hasDerivAt hε hεπ] with z hz
    rw [hz.deriv]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm]
  simpa only [inv_div, div_one] using h.congr' he

lemma sector_log_eventually_ne (ε : ℝ) :
    ∀ᶠ z in sectorFilter ε, Complex.log (1 / z) ≠ 0 := by
  filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz he
  have hh := congrArg Complex.re he
  rw [log_reciprocal_re, Complex.zero_re] at hh
  exact hz.ne' hh

lemma singularInverse_equivalent :
    SectorEquivalent singularInverse (fun z => 4 * z / Complex.log (1 / z)^2) := by
  intro ε hε hεπ
  have hn : ∀ᶠ z in sectorFilter ε, 4 * z / Complex.log (1 / z)^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, sector_log_eventually_ne ε] with z hz hL
    exact div_ne_zero (mul_ne_zero (by norm_num) hz.1) (pow_ne_zero 2 hL)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  change Tendsto (fun z => singularInverse z / (4 * z / Complex.log (1 / z)^2))
    (sectorFilter ε) (𝓝 1)
  have h := (singularInverse_radial_ratio hε hεπ).div
    (logarithmicCenter_ratio_tendsto.mono_left (sector_punctured_le ε)) (by norm_num : (1 : ℂ) ≠ 0)
  have he : (fun z => (singularInverse z / inverseCenter z) /
      (logarithmicCenter z / inverseCenter z)) =ᶠ[sectorFilter ε]
      (fun z => singularInverse z / (4 * z / Complex.log (1 / z)^2)) := by
    filter_upwards [self_mem_nhdsWithin, (radialLog_tendsto ε).eventually_gt_atTop 0]
      with z hz hL
    have hb := inverseCenter_ne_zero hz.1 hL.ne'
    dsimp [logarithmicCenter]
    field_simp
  simpa only [div_one] using h.congr' he

lemma singularInverse_deriv_equivalent :
    SectorEquivalent (deriv singularInverse) (fun z => 4 / Complex.log (1 / z)^2) := by
  intro ε hε hεπ
  have hn : ∀ᶠ z in sectorFilter ε, (4 : ℂ) / Complex.log (1 / z)^2 ≠ 0 := by
    filter_upwards [sector_log_eventually_ne ε] with z hz
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hz)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  change Tendsto (fun z => deriv singularInverse z / (4 / Complex.log (1 / z)^2))
    (sectorFilter ε) (𝓝 1)
  have h := ((singularInverse_deriv_scaled hε hεπ).mul
    ((complex_log_radial_ratio_tendsto ε).pow 2)).div_const 4
  have he : (fun z => (deriv singularInverse z * (radialLog z : ℂ)^2 *
      (Complex.log (1 / z) / (radialLog z : ℂ))^2) / 4) =ᶠ[sectorFilter ε]
      (fun z => deriv singularInverse z / (4 / Complex.log (1 / z)^2)) := by
    filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz
    field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  simpa only [one_pow, mul_one, div_self (by norm_num : (4 : ℂ) ≠ 0)] using h.congr' he

end CriticalFK.F03
