import CriticalFK.F03EllipticPositiveLog
import CriticalFK.F03SectorArc
import CriticalFK.F03SectorLog

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma complexJminus_radial_difference_bounded {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ C : ℝ, ∀ᶠ z in sectorFilter ε, ‖complexJminus z - complexJminus (‖z‖ : ℂ)‖ ≤ C := by
  let C := ‖(-1 / (π : ℂ))‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ᶠ z in sectorFilter ε, ‖z‖ * ‖deriv complexJminus z‖ ≤ C := by
    have h := (sigma_complexJminus_deriv_tendsto hε hεπ).norm.eventually
      (eventually_lt_nhds (lt_add_one ‖(-1 / (π : ℂ))‖))
    filter_upwards [h] with z hz
    simpa only [norm_mul] using hz.le
  obtain ⟨R, hR, hbound⟩ := sector_eventually_radius hb
  refine ⟨π * C, (smallSector_eventually ε hR).mono ?_⟩
  intro z hz
  exact sectorArc_displacement_bound hε hC
    (fun w hw => (complexJminus_hasDerivAt (slitSector_subset_slitPlane hε hw.1)).differentiableAt)
    hbound hz

lemma complexJminus_radial_log_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => complexJminus z / (radialLog z : ℂ)) (sectorFilter ε)
      (𝓝 (1 / (π : ℂ))) := by
  obtain ⟨C, hb⟩ := complexJminus_radial_difference_bounded hε hεπ
  have hdiff := bounded_div_radialLog_tendsto_zero hb
  have hreal := complexJminus_positive_log_limit.comp (sector_norm_tendsto ε)
  change Tendsto (fun z => complexJminus (‖z‖ : ℂ) / (radialLog z : ℂ))
    (sectorFilter ε) (𝓝 (1 / (π : ℂ))) at hreal
  have h := hdiff.add hreal
  have he : (fun z : ℂ =>
      (complexJminus z - complexJminus (‖z‖ : ℂ)) / (radialLog z : ℂ) +
      complexJminus (‖z‖ : ℂ) / (radialLog z : ℂ)) =
      (fun z => complexJminus z / (radialLog z : ℂ)) := by
    funext z
    ring
  simpa only [he, zero_add] using h

lemma complexJminus_log_limit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Tendsto (fun z => complexJminus z / Complex.log (1 / z)) (sectorFilter ε)
      (𝓝 (1 / (π : ℂ))) := by
  have h := (complexJminus_radial_log_limit hε hεπ).div
    (complex_log_radial_ratio_tendsto ε) (by norm_num : (1 : ℂ) ≠ 0)
  have he : (fun z => (complexJminus z / (radialLog z : ℂ)) /
      (Complex.log (1 / z) / (radialLog z : ℂ))) =ᶠ[sectorFilter ε]
      (fun z => complexJminus z / Complex.log (1 / z)) := by
    filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz
    have hn : (radialLog z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    field_simp
  simpa only [div_one] using h.congr' he

lemma complexJminus_sector_equivalent :
    SectorEquivalent complexJminus (fun σ => Complex.log (1 / σ) / (π : ℂ)) := by
  intro ε hε hεπ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hn : ∀ᶠ z in sectorFilter ε, Complex.log (1 / z) / (π : ℂ) ≠ 0 := by
    filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz
    apply div_ne_zero _ hπ
    intro he
    have h := congrArg Complex.re he
    rw [log_reciprocal_re, Complex.zero_re] at h
    linarith
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  change Tendsto (fun z => complexJminus z / (Complex.log (1 / z) / (π : ℂ)))
    (sectorFilter ε) (𝓝 1)
  have h := (complexJminus_log_limit hε hεπ).mul_const (π : ℂ)
  have he : (fun z => (complexJminus z / Complex.log (1 / z)) * (π : ℂ)) =
      (fun z => complexJminus z / (Complex.log (1 / z) / (π : ℂ))) := by
    funext z
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [he, one_div_mul_cancel hπ] at h
  exact h

end CriticalFK.F03
