import CriticalFK.F03Arcsine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Two-sided logarithmic bounds for the arcsine mean of `1/(U+w)`. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P81
open F03

/-- The arcsine expectation of `1/(U+w)`, with the endpoints written as squares. -/
def K (a b w : ℝ) : ℝ := angleAverage (fun θ => 1 / (arcSqrt (a^2) (b^2) θ + w))

lemma root_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (θ : ℝ) :
    0 < arcSqrt (a^2) (b^2) θ :=
  arcSqrt_pos (by positivity) (by gcongr) θ

lemma root_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (θ : ℝ) :
    a ≤ arcSqrt (a^2) (b^2) θ := by
  have h := arcSqrt_lower (A := a^2) (B := b^2) (by positivity) (by gcongr) θ
  rwa [sqrt_sq ha.le] at h

lemma root_ge_sin {a b θ : ℝ} : b * sin θ ≤ arcSqrt (a^2) (b^2) θ := by
  apply le_sqrt_of_sq_le
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (cos θ))]

lemma root_le {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : 0 ≤ θ) :
    arcSqrt (a^2) (b^2) θ ≤ a + b * θ := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : cos θ^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]
  have h2 : sin θ^2 ≤ θ^2 := by
    rw [sq_le_sq, abs_of_nonneg hθ]
    exact abs_sin_le_abs.trans_eq (abs_of_nonneg hθ)
  apply sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg b), mul_nonneg (mul_nonneg ha.le hb.le) hθ]

lemma kernel_continuous {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w) :
    Continuous (fun θ => 1 / (arcSqrt (a^2) (b^2) θ + w)) :=
  continuous_const.div ((arcSqrt_continuous _ _).add continuous_const)
    (fun θ => (add_pos_of_pos_of_nonneg (root_pos ha hab θ) hw).ne')

lemma K_antitone {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w) :
    K a b w ≤ K a b 0 := by
  apply angleAverage_mono (kernel_continuous ha hab hw) (kernel_continuous ha hab le_rfl)
  intro θ _
  have := root_pos ha hab θ
  apply one_div_le_one_div_of_le <;> linarith

lemma K_nonneg {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w) : 0 ≤ K a b w := by
  rw [K, ← angleAverage_const 0]
  apply angleAverage_mono continuous_const (kernel_continuous ha hab hw)
  intro θ _
  have := root_pos ha hab θ
  positivity

lemma K_lower {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w) :
    2/(π*b)*log (b/(a+w)) ≤ K a b w := by
  have hb : 0 < b := ha.trans_le hab
  have hs : 0 < a+w := by linarith
  have hπ := pi_gt_three
  have hd : ∀ θ ∈ uIcc 0 (π/2), HasDerivAt (fun θ => log (a+w+b*θ)/b) (1/(a+w+b*θ)) θ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    have hp : 0 < a+w+b*θ := by nlinarith [mul_nonneg hb.le hθ.1]
    have h1 : HasDerivAt (fun θ : ℝ => a+w+b*θ) b θ := by
      simpa using ((hasDerivAt_id θ).const_mul b).const_add (a+w)
    have h2 := (h1.log hp.ne').div_const b
    rwa [div_right_comm, div_self hb.ne'] at h2
  have hc : ContinuousOn (fun θ => 1/(a+w+b*θ)) (uIcc 0 (π/2)) := by
    apply continuousOn_const.div (by fun_prop)
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    nlinarith [mul_nonneg hb.le hθ.1]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hle : (∫ θ in (0:ℝ)..π/2, 1/(a+w+b*θ)) ≤
      ∫ θ in (0:ℝ)..π/2, 1/(arcSqrt (a^2) (b^2) θ+w) := by
    apply intervalIntegral.integral_mono_on (by positivity) hc.intervalIntegrable
      ((kernel_continuous ha hab hw).intervalIntegrable _ _)
    intro θ hθ
    have h1 := root_pos ha hab θ
    have h2 := root_le ha hab hθ.1
    apply one_div_le_one_div_of_le <;> linarith
  have hlog : log b ≤ log (a+w+b*(π/2)) := by
    apply log_le_log hb
    nlinarith
  rw [hi, mul_zero, add_zero] at hle
  have h3 : log (b/(a+w))/b ≤ ∫ θ in (0:ℝ)..π/2, 1/(arcSqrt (a^2) (b^2) θ+w) := by
    refine le_trans ?_ hle
    rw [log_div hb.ne' hs.ne', ← sub_div]
    gcongr
  calc 2/(π*b)*log (b/(a+w)) = 2/π*(log (b/(a+w))/b) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma inv_sin_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π/2) : 1/sin θ ≤ 1/θ+1 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h2 : θ ≤ 2 := by linarith [pi_lt_four]
  have h3 := sin_ge_sub_cube h0.le
  have h4 : θ < 1.6 := by linarith [pi_lt_d2]
  rw [div_add_one h0.ne', div_le_div_iff₀ hs h0]
  have : (θ-θ^3/6)*(1+θ) ≤ sin θ*(1+θ) := mul_le_mul_of_nonneg_right h3 (by linarith)
  nlinarith [mul_pos h0 h0, mul_nonneg (mul_pos h0 h0).le
    (show 0 ≤ 1-θ/6-θ^2/6 by nlinarith)]

lemma K_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    K a b 0 ≤ 2/(π*b)*(log (b/a)+4) := by
  have hb : 0 < b := ha.trans_le hab
  have hπ := pi_gt_three
  have hs0 : 0 < a/b := by positivity
  have hs1 : a/b ≤ 1 := (div_le_one hb).mpr hab
  have hcont := kernel_continuous (w := 0) ha hab le_rfl
  have h1 : (∫ θ in (0:ℝ)..a/b, 1/(arcSqrt (a^2) (b^2) θ+0)) ≤ 1/b := by
    calc _ ≤ ∫ θ in (0:ℝ)..a/b, 1/a := by
          apply intervalIntegral.integral_mono_on hs0.le (hcont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
          intro θ _
          rw [add_zero]
          exact one_div_le_one_div_of_le ha (root_ge ha hab θ)
      _ = 1/b := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          field_simp
  have hc : ContinuousOn (fun θ : ℝ => (1/θ+1)/b) (uIcc (a/b) (π/2)) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.add _ continuousOn_const
    apply continuousOn_const.div continuousOn_id
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    exact (hs0.trans_le hθ.1).ne'
  have h2 : (∫ θ in a/b..π/2, 1/(arcSqrt (a^2) (b^2) θ+0)) ≤ ∫ θ in a/b..π/2, (1/θ+1)/b := by
    apply intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      hc.intervalIntegrable
    intro θ hθ
    have hθ0 := hs0.trans_le hθ.1
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2])
    rw [add_zero]
    calc _ ≤ 1/(b*sin θ) := one_div_le_one_div_of_le (by positivity) root_ge_sin
      _ = (1/sin θ)/b := by field_simp
      _ ≤ _ := by
        gcongr
        exact inv_sin_le hθ0 hθ.2
  have h3 : (∫ θ in a/b..π/2, (1/θ+1)/b) = (log (π/2/(a/b))+(π/2-a/b))/b := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
      integral_one_div_of_pos hs0 (by positivity)]
    · simp
    · apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.div continuousOn_id
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      exact (hs0.trans_le hθ.1).ne'
    · exact continuous_const.intervalIntegrable _ _
  have h4 : log (π/2/(a/b)) ≤ log (b/a)+1 := by
    have he : π/2/(a/b) = (b/a)*(π/2) := by field_simp
    rw [he, log_mul (by positivity) (by positivity)]
    have := log_le_sub_one_of_pos (show 0 < π/2 by positivity)
    linarith [pi_lt_four]
  have h5 : (∫ θ in (0:ℝ)..π/2, 1/(arcSqrt (a^2) (b^2) θ+0)) ≤ (log (b/a)+4)/b := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (a/b))
      (hcont.intervalIntegrable (a/b) (π/2))]
    calc _ ≤ 1/b+(log (π/2/(a/b))+(π/2-a/b))/b := add_le_add h1 (h2.trans_eq h3)
      _ = (1+(log (π/2/(a/b))+(π/2-a/b)))/b := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [pi_lt_four]) hb.le
  calc K a b 0 ≤ 2/π*((log (b/a)+4)/b) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by field_simp

/-- The value at `w=0` is the inverse arcsine moment. -/
lemma K_zero (a b : ℝ) : K a b 0 = moment (a^2) (b^2) (-1) := by
  simp only [K, moment, add_zero, zpow_neg_one, one_div]

end CriticalFK.P81
