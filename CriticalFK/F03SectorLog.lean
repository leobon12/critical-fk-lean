import CriticalFK.F03SectorGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def radialLog (z : ℂ) : ℝ := Real.log (1 / ‖z‖)

lemma sector_eventually_radius {ε : ℝ} {P : ℂ → Prop}
    (h : ∀ᶠ z in sectorFilter ε, P z) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ smallSector ε R, P z := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨R, hR, fun z hz => hsub ⟨hz.2, hz.1⟩⟩

lemma smallSector_eventually (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ z in sectorFilter ε, z ∈ smallSector ε R := by
  have hball : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Metric.ball 0 R := Metric.ball_mem_nhds _ hR
  have hs : ∀ᶠ z in sectorFilter ε, z ∈ slitSector ε := self_mem_nhdsWithin
  exact hs.and (hball.filter_mono nhdsWithin_le_nhds)

lemma sector_norm_tendsto (ε : ℝ) :
    Tendsto (fun z : ℂ => ‖z‖) (sectorFilter ε) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [norm_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun z : ℂ => z) (sectorFilter ε) (𝓝 0)).norm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr hz.1

lemma radialLog_tendsto (ε : ℝ) : Tendsto radialLog (sectorFilter ε) atTop := by
  have h := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (sector_norm_tendsto ε))
  change Tendsto (fun z : ℂ => Real.log (1 / ‖z‖)) (sectorFilter ε) atTop
  simpa only [Function.comp_def, one_div, Real.log_inv] using h

lemma inv_radialLog_tendsto (ε : ℝ) :
    Tendsto (fun z => (radialLog z)⁻¹) (sectorFilter ε) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (radialLog_tendsto ε)

lemma log_reciprocal_re (z : ℂ) : (Complex.log (1 / z)).re = radialLog z := by
  simp only [Complex.log_re, norm_div, norm_one, radialLog]

lemma log_reciprocal_radial_bound (z : ℂ) :
    ‖Complex.log (1 / z) - (radialLog z : ℂ)‖ ≤ π := by
  have he : Complex.log (1 / z) - (radialLog z : ℂ) =
      ((Complex.log (1 / z)).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, log_reciprocal_re, mul_zero, zero_mul,
      mul_one, add_zero, sub_zero, sub_self]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.log_im]
  exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

lemma bounded_div_radialLog_tendsto_zero {ε C : ℝ} {f : ℂ → ℂ}
    (hb : ∀ᶠ z in sectorFilter ε, ‖f z‖ ≤ C) :
    Tendsto (fun z => f z / (radialLog z : ℂ)) (sectorFilter ε) (𝓝 0) := by
  have hp : ∀ᶠ z in sectorFilter ε, 0 < radialLog z := (radialLog_tendsto ε).eventually_gt_atTop 0
  have hbound : ∀ᶠ z in sectorFilter ε, ‖f z / (radialLog z : ℂ)‖ ≤ C * (radialLog z)⁻¹ := by
    filter_upwards [hb, hp] with z hz hpos
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hz hpos.le
  apply squeeze_zero_norm' hbound
  simpa only [mul_zero] using (inv_radialLog_tendsto ε).const_mul C

lemma complex_log_radial_ratio_tendsto (ε : ℝ) :
    Tendsto (fun z => Complex.log (1 / z) / (radialLog z : ℂ)) (sectorFilter ε) (𝓝 1) := by
  have h := bounded_div_radialLog_tendsto_zero
    (ε := ε) (Eventually.of_forall log_reciprocal_radial_bound)
  have he : (fun z => (Complex.log (1 / z) - (radialLog z : ℂ)) / (radialLog z : ℂ)) =ᶠ[sectorFilter ε]
      (fun z => Complex.log (1 / z) / (radialLog z : ℂ) - 1) := by
    filter_upwards [(radialLog_tendsto ε).eventually_gt_atTop 0] with z hz
    have hn : (radialLog z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    rw [sub_div, div_self hn]
  have h' := (h.congr' he).add_const 1
  simpa only [zero_add, sub_add_cancel] using h'

end CriticalFK.F03
