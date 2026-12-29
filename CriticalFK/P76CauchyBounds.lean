import CriticalFK.P76HolderDensity
import CriticalFK.P76PVSymmetry
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76

def pairedCauchy (ρ : ℝ → ℝ) (y u : ℝ) : ℝ :=
  (ρ (y-u)-ρ (y+u))/u

lemma pairedCauchy_bound {ρ : ℝ → ℝ} {C : ℝ}
    (hh : ∀ v w, |ρ v-ρ w| ≤ C*sqrt |v-w|) (y : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖pairedCauchy ρ y u‖ ≤ C*sqrt 2/sqrt u := by
  have hs : sqrt (|(y-u)-(y+u)|) = sqrt 2*sqrt u := by
    rw [show (y-u)-(y+u) = -(2*u) by ring, abs_neg,
      abs_of_pos (mul_pos (by norm_num) hu), sqrt_mul (by norm_num)]
  have h := hh (y-u) (y+u)
  rw [hs] at h
  rw [pairedCauchy, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu]
  calc
    _ ≤ C*(sqrt 2*sqrt u)/u := div_le_div_of_nonneg_right h hu.le
    _ = _ := by
      field_simp [(sqrt_pos.mpr hu).ne']
      rw [sq_sqrt hu.le]

lemma inverse_sqrt_intervalIntegrable {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (fun u : ℝ => 1/sqrt u) volume 0 L := by
  apply (intervalIntegral.intervalIntegrable_rpow' (r := -(1/2:ℝ)) (by norm_num)).congr
  intro u hu
  rw [uIoc_of_le hL] at hu
  dsimp only
  rw [rpow_neg hu.1.le, ← sqrt_eq_rpow, one_div]

theorem pairedCauchy_intervalIntegrable {ρ : ℝ → ℝ} {C L : ℝ}
    (hρ : Continuous ρ) (hL : 0 ≤ L)
    (hh : ∀ v w, |ρ v-ρ w| ≤ C*sqrt |v-w|) (y : ℝ) :
    IntervalIntegrable (pairedCauchy ρ y) volume 0 L := by
  apply ((inverse_sqrt_intervalIntegrable hL).const_mul (C*sqrt 2)).mono_fun'
  · unfold pairedCauchy
    exact ((hρ.measurable.comp (by fun_prop)).sub
      (hρ.measurable.comp (by fun_prop))).div measurable_id |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hL] at hu
    simpa only [mul_one_div] using pairedCauchy_bound hh y hu.1

theorem pairedCauchy_integral_bound {ρ : ℝ → ℝ} {C L ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hεL : ε ≤ L)
    (hh : ∀ v w, |ρ v-ρ w| ≤ C*sqrt |v-w|) (y : ℝ) :
    ‖∫ u in ε..L, pairedCauchy ρ y u‖ ≤ ∫ u in 0..L, C*sqrt 2/sqrt u := by
  have hi : IntervalIntegrable (fun u : ℝ => C*sqrt 2/sqrt u) volume 0 L := by
    simpa only [mul_one_div] using
      (inverse_sqrt_intervalIntegrable (hε.trans hεL)).const_mul (C*sqrt 2)
  calc
    _ ≤ ∫ u in ε..L, C*sqrt 2/sqrt u := by
      apply intervalIntegral.norm_integral_le_of_norm_le hεL
      · exact Eventually.of_forall (fun u hu => pairedCauchy_bound hh y (hε.trans_lt hu.1))
      · exact hi.mono_set' (by
          rw [uIoc_of_le hεL, uIoc_of_le (hε.trans hεL)]
          exact Ioc_subset_Ioc hε le_rfl)
    _ ≤ _ := intervalIntegral.integral_mono_interval hε hεL le_rfl
      (Eventually.of_forall (fun u => div_nonneg (mul_nonneg hC (sqrt_nonneg _))
        (sqrt_nonneg u))) hi

end CriticalFK.P76
