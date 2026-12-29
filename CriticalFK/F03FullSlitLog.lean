import CriticalFK.F03ArcGrowth
import CriticalFK.F03EllipticSectorLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma slitSector_zero_refinement {z : ℂ} (hz : z ∈ slitSector 0) :
    ∃ ε : ℝ, 0 < ε ∧ z ∈ slitSector ε := by
  refine ⟨(π - |z.arg|) / 2, ?_, hz.1, ?_⟩ <;> dsimp [slitSector] at * <;> linarith [hz.2]

lemma radius_tendsto_sector (ε : ℝ) {η : ℝ} (hη : η < π) :
    Tendsto (fun z : ℂ => (‖z‖ : ℂ)) (sectorFilter ε) (sectorFilter η) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hn := (sector_norm_tendsto ε).mono_right nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hn
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ofReal_pos_mem_sector hη (norm_pos_iff.mpr hz.1)

lemma radius_complexJminus_tendsto (ε : ℝ) :
    Tendsto (fun z : ℂ => (‖z‖ : ℂ) * complexJminus (‖z‖ : ℂ))
      (sectorFilter ε) (𝓝 0) := by
  exact (sigma_complexJminus_tendsto (by positivity : (0 : ℝ) < π / 2)
    (by linarith [pi_pos] : π / 2 < π)).comp
    (radius_tendsto_sector ε (by linarith [pi_pos] : π / 2 < π))

lemma complexJminus_full_radial_difference_bounded :
    ∀ᶠ z in sectorFilter 0, ‖complexJminus z - complexJminus (‖z‖ : ℂ)‖ ≤ 4 * π := by
  have hb := (radius_complexJminus_tendsto 0).norm.eventually
    (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  filter_upwards [self_mem_nhdsWithin, hb,
    smallSector_eventually 0 (by positivity : (0 : ℝ) < 1 / (2 * π))] with z hz hnorm hsmall
  obtain ⟨ε, hε, hzε⟩ := slitSector_zero_refinement hz
  have hr : ‖z‖ ≤ 1 / (2 * π) :=
    (show ‖z‖ < 1 / (2 * π) by simpa only [Metric.mem_ball, dist_zero_right] using hsmall.2).le
  have h := complexJminus_uniform_arc_bound hε hzε hr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at hnorm
  nlinarith [pi_pos]

/-- The logarithmic estimate is uniform on the entire open slit plane. -/
lemma complexJminus_full_radial_log_limit :
    Tendsto (fun z => complexJminus z / (radialLog z : ℂ)) (sectorFilter 0)
      (𝓝 (1 / (π : ℂ))) := by
  have hd := bounded_div_radialLog_tendsto_zero complexJminus_full_radial_difference_bounded
  have hr := complexJminus_positive_log_limit.comp (sector_norm_tendsto 0)
  change Tendsto (fun z => complexJminus (‖z‖ : ℂ) / (radialLog z : ℂ))
    (sectorFilter 0) (𝓝 (1 / (π : ℂ))) at hr
  have h := hd.add hr
  have he : (fun z : ℂ => (complexJminus z - complexJminus (‖z‖ : ℂ)) / (radialLog z : ℂ) +
      complexJminus (‖z‖ : ℂ) / (radialLog z : ℂ)) =
      (fun z => complexJminus z / (radialLog z : ℂ)) := by funext z; ring
  simpa only [he, zero_add] using h

lemma norm_mul_radialLog_tendsto (ε : ℝ) :
    Tendsto (fun z : ℂ => ‖z‖ * radialLog z) (sectorFilter ε) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp (sector_norm_tendsto ε)
  simpa only [Function.comp_def, radialLog, one_div, Real.log_inv, rpow_one,
    neg_mul, mul_neg, mul_comm, neg_zero] using h.neg

lemma sigma_complexJminus_tendsto_full :
    Tendsto (fun z => z * complexJminus z) (sectorFilter 0) (𝓝 0) := by
  have hn : Tendsto (fun z : ℂ => z * (radialLog z : ℂ)) (sectorFilter 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (norm_mul_radialLog_tendsto 0).congr'
    filter_upwards [(radialLog_tendsto 0).eventually_gt_atTop 0] with z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  have h := hn.mul complexJminus_full_radial_log_limit
  have he : (fun z : ℂ => z * (radialLog z : ℂ) *
      (complexJminus z / (radialLog z : ℂ))) =ᶠ[sectorFilter 0]
      (fun z => z * complexJminus z) := by
    filter_upwards [(radialLog_tendsto 0).eventually_gt_atTop 0] with z hz
    field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  simpa only [zero_mul] using h.congr' he

end CriticalFK.F03
