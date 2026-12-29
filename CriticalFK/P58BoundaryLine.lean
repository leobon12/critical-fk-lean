import CriticalFK.P58Polar
import CriticalFK.S32TruthTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

def radialLog (F : ℝ → ℝ) (x : ℝ) : ℝ := ‖x‖⁻¹ * F (1 - Real.log ‖x‖)

lemma measurable_radialLog {F : ℝ → ℝ} (mF : Measurable F) : Measurable (radialLog F) :=
  measurable_norm.inv.mul (mF.comp (measurable_const.sub measurable_norm.log))

lemma integrable_radialLog {F : ℝ → ℝ} (_mF : Measurable F) (iF : Integrable F) :
    Integrable (radialLog F) := by
  have hF : Integrable (fun u : ℝ => F (1 - u)) := iF.comp_sub_left 1
  have hR : IntegrableOn (fun r : ℝ => r⁻¹ * F (1 - Real.log r)) (Ioi 0) := by
    simpa only [smul_eq_mul] using
      (integrableOn_comp_log_Ioi_zero (fun u => F (1 - u))).mpr hF
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun r => r⁻¹ * F (1 - Real.log r))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hR
  apply (hg.add hg.comp_neg).congr
  exact ae_of_all _ fun x => by
    dsimp only [Pi.add_apply]
    rcases lt_trichotomy x 0 with hx | hx | hx
    · simp [g, radialLog, Real.norm_eq_abs, abs_of_neg hx, hx, neg_pos.mpr hx, not_lt.mpr hx.le]
    · simp [g, radialLog, hx]
    · simp [g, radialLog, Real.norm_eq_abs, abs_of_pos hx, hx, not_lt.mpr hx.le]

def logMajorant (C c : ℝ) (p : ℕ) (z : ℝ) : ℝ :=
  (Real.exp 1 * C * 2 ^ p) * radialLog (logProfile c p) z

lemma logMajorant_integrable {c : ℝ} (hc : 0 < c) (C : ℝ) (p : ℕ) :
    Integrable (logMajorant C c p) :=
  (integrable_radialLog (measurable_logProfile c p) (integrable_logProfile hc p)).const_mul _

lemma logMajorant_measurable (C c : ℝ) (p : ℕ) : Measurable (logMajorant C c p) :=
  (measurable_radialLog (measurable_logProfile c p)).const_mul _

lemma logMajorant_nonneg {C : ℝ} (hC : 0 ≤ C) (c : ℝ) (p : ℕ) (z : ℝ) :
    0 ≤ logMajorant C c p z := by
  apply mul_nonneg (by positivity)
  apply mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
  unfold logProfile Set.indicator
  split_ifs with hu
  · exact mul_nonneg (pow_nonneg (le_of_lt (lt_trans (by norm_num) hu)) _) (Real.exp_pos _).le
  · exact le_rfl

lemma logMajorant_zero (C c : ℝ) (p : ℕ) : logMajorant C c p 0 = 0 := by
  simp [logMajorant, radialLog]

lemma nearEnvelope_le_logMajorant {C c : ℝ} (hC : 0 ≤ C) (p : ℕ)
    {x y : ℝ} (hxy : x ≠ y) (hu : 1 < separationTime x y) :
    nearEnvelope C c p x y ≤ logMajorant C c p (x - y) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let u := separationTime x y
  have hu' : 1 < u := hu
  have heu : u = 1 - Real.log ‖x - y‖ := by
    simp [u, separationTime, Real.log_div, add_comm, sub_eq_add_neg]
  have hex : Real.exp u = Real.exp 1 * ‖x - y‖⁻¹ := by
    rw [heu]
    rw [Real.exp_sub, Real.exp_log hr, div_eq_mul_inv]
  have hp : (1 + u) ^ p ≤ (2 * u) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  have h0 : 0 ≤ u := by linarith
  change _ ≤ (Real.exp 1 * C * 2 ^ p) * (‖x - y‖⁻¹ * logProfile c p (1 - Real.log ‖x - y‖))
  rw [← heu, logProfile, indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu')]
  simp only [nearEnvelope, hxy, ite_false]
  change C * (1 + max 0 u) ^ p * Real.exp (u - c * barrier u) ≤ _
  rw [max_eq_right h0]
  change C * (1 + u) ^ p * Real.exp (u - c * barrier u) ≤ _
  calc
    _ ≤ C * (2 * u) ^ p * Real.exp (u - c * barrier u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, Real.exp_sub, hex, div_eq_mul_inv, ← Real.exp_neg]; ring

end CriticalFK.P58.Boundary
