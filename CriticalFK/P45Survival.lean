import CriticalFK.P45Gaussian

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P45
open S31 MoT.S04L1

lemma kernel_interval_le {t : ℝ} (ht : 0 ≤ t) {l u : ℝ} (hlu : l ≤ u) :
    (∫ x in l..u, gKer 1 t x) ≤ (u - l) / Real.sqrt (2 * Real.pi * t) := by
  have hc : Continuous (gKer 1 t) := by unfold gKer; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hlu (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun x _ => kernel_le t x ht)
  simpa [div_eq_mul_inv] using h

lemma kernel_tail_le_one {t : ℝ} (ht : 0 < t) (l : ℝ) :
    (∫ x in Ioi l, gKer 1 t x) ≤ 1 := by
  have hi : Integrable (gKer 1 t) := by simpa using integrable_kernel ht.le 0
  have h := setIntegral_le_integral hi (ae_of_all _ (gKer_nonneg 1 t))
    (s := Ioi l)
  have he : (∫ x, gKer 1 t x) = 1 := by simpa using integral_kernel ht 0
  exact h.trans_eq he

lemma survival_bound (h : S31.B2_KilledDensity) {δ t R : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (hR : 0 < R) :
    (brownLaw (brownAlive δ 0 t R)).toReal ≤
      2 * R / Real.sqrt (2 * Real.pi * t) + 2 * δ * R := by
  rw [survival_formula h hδ ht hR]
  have hi := kernel_interval_le ht.le (l := -(R + δ * t))
    (u := -(-R + δ * t)) (by linarith)
  have hn : 0 ≤ 1 - Real.exp (-2 * δ * R) := by
    have := Real.exp_le_one_iff.mpr (show -2 * δ * R ≤ 0 by nlinarith [hδ.1])
    linarith
  have he : 1 - Real.exp (-2 * δ * R) ≤ 2 * δ * R := by
    linarith [Real.add_one_le_exp (-2 * δ * R)]
  have hx := mul_le_mul_of_nonneg_left (kernel_tail_le_one ht (-(-R + δ * t))) hn
  have ha : -(-R + δ * t) - -(R + δ * t) = 2 * R := by ring
  rw [ha] at hi
  linarith

lemma sqrt_survival_const {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Real.sqrt t * (2 * R / Real.sqrt (2 * Real.pi * t)) =
      Real.sqrt (2 / Real.pi) * R := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num)]
  field_simp
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- Reflection and completing the square, with only the named killed-density input. -/
theorem survival_of_killedDensity (h : S31.B2_KilledDensity) : S31.B4_Survival := by
  constructor
  · intro T hT R hR
    rcases hT.eq_or_lt with rfl | hT
    · simp only [Real.sqrt_zero, zero_mul]
      positivity
    · have hb := survival_bound h (δ := 0) (by norm_num) hT hR
      simp only [mul_zero, zero_mul, add_zero] at hb
      exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg T)).trans_eq
        (sqrt_survival_const hT R)
  · refine ⟨2 + 2 / Real.sqrt (2 * Real.pi), by positivity, ?_⟩
    intro δ hδ T hT R hR
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
    have hp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hfac : 2 * R / Real.sqrt (2 * Real.pi * T) =
        (2 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt T) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      ring
    refine (survival_bound h hδ hT hR).trans ?_
    rw [hfac]
    have hδ0 := hδ.1
    have hc : 0 ≤ 2 / Real.sqrt (2 * Real.pi) := by positivity
    have ht0 : 0 ≤ 1 / Real.sqrt T := by positivity
    nlinarith [mul_nonneg (mul_nonneg hc hR.le) hδ0,
      mul_nonneg hR.le ht0]

end CriticalFK.P45
