import CriticalFK.F03FullSlitLog
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma inverse_sqrt_abs_intervalIntegrable (a b x : ℝ) :
    IntervalIntegrable (fun t => 1 / sqrt |t - x|) volume a b := by
  have hm : Measurable (fun t : ℝ => 1 / sqrt |t|) :=
    measurable_const.div (continuous_sqrt.comp continuous_abs).measurable
  have hlocal : LocallyIntegrable (fun t : ℝ => 1 / sqrt |t|) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) _ hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / sqrt |t|),
      Real.norm_eq_abs, one_mul, Real.rpow_neg (abs_nonneg t), ← Real.sqrt_eq_rpow, one_div]
  have hi : IntervalIntegrable (fun t : ℝ => 1 / sqrt |t|) volume (a - x) (b - x) := by
    exact (hlocal.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  simpa only [sub_add_cancel] using hi.comp_sub_right x

lemma sin_square_difference (θ α : ℝ) :
    sin θ ^ 2 - sin α ^ 2 = sin (θ - α) * sin (θ + α) := by
  rw [sin_sub, sin_add]
  linear_combination -(sin θ ^ 2) * (cos_sq_add_sin_sq α) +
    sin α ^ 2 * (cos_sq_add_sin_sq θ)

lemma negative_cut_simple_zero {A : ℝ} (hA : A < 0) :
    ∃ α ∈ Ioo 0 (π / 2), cutParam A 1 α = 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Icc 0 (π / 2), C * |θ - α| ≤ |cutParam A 1 θ| := by
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hzmem : (0 : ℝ) ∈ Icc (cutParam A 1 0) (cutParam A 1 (π / 2)) := by
    rw [cutParam_zero, cutParam_half_pi]
    exact ⟨hA.le, zero_le_one⟩
  obtain ⟨α, hα, hz⟩ := intermediate_value_Icc hp (cutParam_continuous A 1).continuousOn hzmem
  have hα0 : 0 < α := by
    rcases hα.1.eq_or_lt with he | he
    · rw [← he, cutParam_zero] at hz
      exact False.elim (hA.ne hz)
    · exact he
  have hαπ : α < π / 2 := by
    rcases hα.2.eq_or_lt with he | he
    · rw [he, cutParam_half_pi] at hz
      norm_num at hz
    · exact he
  have hsin (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) : 0 < sin (θ + α) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) (π / 2)).Nonempty from ⟨0, le_rfl, hp⟩)
    (by fun_prop : ContinuousOn (fun θ : ℝ => sin (θ + α)) (Icc 0 (π / 2)))
  let C := (1 - A) * sin (u + α) * (2 / π)
  have hC : 0 < C := mul_pos (mul_pos (by linarith) (hsin u hu)) (by positivity)
  refine ⟨α, ⟨hα0, hαπ⟩, hz, C, hC, ?_⟩
  intro θ hθ
  have he : cutParam A 1 θ = (1 - A) * sin (θ - α) * sin (θ + α) := by
    rw [mul_assoc, ← sin_square_difference]
    dsimp [cutParam] at hz ⊢
    linear_combination hz + A * (cos_sq_add_sin_sq θ) - A * (cos_sq_add_sin_sq α)
  rw [he, abs_mul, abs_mul, abs_of_pos (show 0 < 1 - A by linarith), abs_of_pos (hsin θ hθ)]
  have hsinlow := mul_abs_le_abs_sin (x := θ - α)
    (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hmin' : sin (u + α) ≤ sin (θ + α) := hmin hθ
  calc
    C * |θ - α| = (1 - A) * ((2 / π) * |θ - α|) * sin (u + α) := by dsimp [C]; ring
    _ ≤ (1 - A) * |sin (θ - α)| * sin (θ + α) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsinlow (by linarith)
      · exact hmin'
      · exact (hsin u hu).le
      · exact mul_nonneg (by linarith) (abs_nonneg _)

/-- The real-axis branch point in the angle integral has an integrable square-root singularity. -/
lemma negative_cut_inverse_root_integrable {A : ℝ} (hA : A < 0) :
    IntervalIntegrable (fun θ => 1 / sqrt |cutParam A 1 θ|) volume 0 (π / 2) := by
  obtain ⟨α, hα, hz, C, hC, hbound⟩ := negative_cut_simple_zero hA
  have hi := (inverse_sqrt_abs_intervalIntegrable 0 (π / 2) α).const_mul (1 / sqrt C)
  have hm : Measurable (fun θ => 1 / sqrt |cutParam A 1 θ|) :=
    measurable_const.div ((continuous_sqrt.comp ((cutParam_continuous A 1).abs)).measurable)
  apply hi.mono_fun' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / sqrt |cutParam A 1 θ|)]
  by_cases he : θ = α
  · subst θ
    simp [hz]
  · have hθpos : 0 < |θ - α| := abs_pos.mpr (sub_ne_zero.mpr he)
    have h := Real.sqrt_le_sqrt (hbound θ ⟨hθ.1.le, hθ.2⟩)
    rw [Real.sqrt_mul hC.le] at h
    have hle := one_div_le_one_div_of_le (mul_pos (sqrt_pos.mpr hC) (sqrt_pos.mpr hθpos)) h
    simpa only [one_div, mul_inv_rev, mul_comm] using hle

end CriticalFK.F03
