import CriticalFK.S31StatementsCircles
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

def radialLog (F : ℝ → ℝ) (z : ℂ) : ℝ := ‖z‖⁻¹ ^ 2 * F (1 - Real.log ‖z‖)

lemma measurable_radialLog {F : ℝ → ℝ} (mF : Measurable F) : Measurable (radialLog F) :=
  (measurable_norm.inv.pow_const 2).mul (mF.comp (measurable_const.sub measurable_norm.log))

lemma integrable_radialLog {F : ℝ → ℝ} (mF : Measurable F) (iF : Integrable F) :
    Integrable (radialLog F) := by
  have hF : Integrable (fun u : ℝ => F (1 - u)) := iF.comp_sub_left 1
  have hR : IntegrableOn (fun r : ℝ => r⁻¹ * F (1 - Real.log r)) (Ioi 0) := by
    simpa only [smul_eq_mul] using
      (integrableOn_comp_log_Ioi_zero (fun u => F (1 - u))).mpr hF
  have hP : IntegrableOn (fun p : ℝ × ℝ => p.1⁻¹ * F (1 - Real.log p.1))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hR.comp_fst (volume.restrict (Ioo (-Real.pi) Real.pi))
  have hJ : IntegrableOn (fun p : ℝ × ℝ => p.1 * radialLog F (Complex.polarCoord.symm p))
      polarCoord.target := by
    rw [polarCoord_target]
    apply hP.congr_fun _ (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    simp only [radialLog, Complex.norm_polarCoord_symm, abs_of_pos (show 0 < p.1 from hp.1)]
    field_simp [ne_of_gt (show 0 < p.1 from hp.1)]
  refine ⟨(measurable_radialLog mF).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖radialLog F z‖)]
  have he : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      ENNReal.ofReal ‖radialLog F (Complex.polarCoord.symm p)‖) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal ‖p.1 * radialLog F (Complex.polarCoord.symm p)‖ := by
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    dsimp only
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_pos (show 0 < p.1 from hp.1),
      ENNReal.ofReal_mul (show 0 ≤ p.1 from le_of_lt hp.1)]
    rfl
  rw [he]
  exact (hasFiniteIntegral_iff_norm _).1 hJ.hasFiniteIntegral

def logProfile (c : ℝ) (p : ℕ) : ℝ → ℝ :=
  (Ioi (1 : ℝ)).indicator (fun u => u ^ p * Real.exp (-c * barrier u))

def logMajorant (C c : ℝ) (p : ℕ) (z : ℂ) : ℝ :=
  (Real.exp 2 * C * 2 ^ p) * radialLog (logProfile c p) z

lemma measurable_logProfile (c : ℝ) (p : ℕ) : Measurable (logProfile c p) :=
  ((measurable_id.pow_const p).mul
    ((measurable_id.pow_const (1 / 8 : ℝ)).const_mul (-c)).exp).indicator measurableSet_Ioi

lemma integrable_logProfile {c : ℝ} (hc : 0 < c) (p : ℕ) : Integrable (logProfile c p) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (p : ℝ)) (p := (1 / 8 : ℝ)) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg p) : (-1 : ℝ) < p)
    (by norm_num : (0 : ℝ) < 1 / 8) hc
  have hh' : IntegrableOn (fun u : ℝ => u ^ p * Real.exp (-c * barrier u)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, barrier] using hh
  exact hh'.mono_set (Ioi_subset_Ioi (by norm_num))

lemma logMajorant_integrable {c : ℝ} (hc : 0 < c) (C : ℝ) (p : ℕ) :
    Integrable (logMajorant C c p) :=
  (integrable_radialLog (measurable_logProfile c p) (integrable_logProfile hc p)).const_mul _

lemma logMajorant_measurable (C c : ℝ) (p : ℕ) : Measurable (logMajorant C c p) :=
  (measurable_radialLog (measurable_logProfile c p)).const_mul _

lemma logMajorant_nonneg {C : ℝ} (hC : 0 ≤ C) (c : ℝ) (p : ℕ) (z : ℂ) :
    0 ≤ logMajorant C c p z := by
  apply mul_nonneg (by positivity)
  apply mul_nonneg (sq_nonneg _)
  unfold logProfile Set.indicator
  split_ifs with hu
  · exact mul_nonneg (pow_nonneg (le_of_lt (lt_trans (by norm_num) hu)) _) (Real.exp_pos _).le
  · exact le_rfl

lemma logMajorant_zero (C c : ℝ) (p : ℕ) : logMajorant C c p 0 = 0 := by
  simp [logMajorant, radialLog]

lemma nearEnvelope_le_logMajorant {C c : ℝ} (hC : 0 ≤ C) (p : ℕ)
    {x y : ℂ} (hxy : x ≠ y) (hu : 1 < separationTime x y) :
    nearEnvelope C c p x y ≤ logMajorant C c p (x - y) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let u := separationTime x y
  have hu' : 1 < u := hu
  have heu : u = 1 - Real.log ‖x - y‖ := by
    simp [u, separationTime, Real.log_div, add_comm, sub_eq_add_neg]
  have hex : Real.exp (2 * u) = Real.exp 2 * ‖x - y‖⁻¹ ^ 2 := by
    rw [heu]
    have he : 2 * (1 - Real.log ‖x - y‖) = 2 + (-Real.log ‖x - y‖) + (-Real.log ‖x - y‖) := by ring
    rw [he, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hr]
    ring
  have hp : (1 + u) ^ p ≤ (2 * u) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  have h0 : 0 ≤ u := by linarith
  change _ ≤ (Real.exp 2 * C * 2 ^ p) * (‖x - y‖⁻¹ ^ 2 * logProfile c p (1 - Real.log ‖x - y‖))
  rw [← heu, logProfile, indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu')]
  simp only [nearEnvelope, hxy, ite_false]
  change C * (1 + max 0 u) ^ p * Real.exp (2 * u - c * barrier u) ≤ _
  rw [max_eq_right h0]
  change C * (1 + u) ^ p * Real.exp (2 * u - c * barrier u) ≤ _
  calc
    _ ≤ C * (2 * u) ^ p * Real.exp (2 * u - c * barrier u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, Real.exp_sub, hex, div_eq_mul_inv, ← Real.exp_neg]; ring

end CriticalFK.P58
