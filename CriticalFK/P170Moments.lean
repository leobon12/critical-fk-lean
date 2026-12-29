import CriticalFK.S08StatementsPalm
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Gamma

/-! P170: the perimeter integral of the separated cut density, and its exact moments
(P5.9c first coefficient, P5.9d substep), page 68. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P170
open S08

theorem density_eq {r C s v : ℝ} (hr : 0 < r) (hs : 0 < s) (hv : 0 < v) (hv1 : v < 1) (p : ℝ) :
    ENNReal.ofReal (s ^ p) * palmDensity r C (s, v) =
      ENNReal.ofReal (C / Real.Gamma r ^ 2 * (v * (1 - v)) ^ (-1 - r) *
        (s ^ (2 * r - 3 + p) * Real.exp (-(v * (1 - v))⁻¹ * s ^ (2 : ℝ)))) := by
  have hw : 0 < 1 - v := by linarith
  have hG := Real.Gamma_pos_of_pos hr
  have h1 : (0 : ℝ) ≤ s ^ (2 * r) / Real.Gamma r * v ^ (-1 - r) * Real.exp (-(s ^ 2) / v) := by positivity
  have h2 : (0 : ℝ) ≤ s ^ (2 * r) / Real.Gamma r * (1 - v) ^ (-1 - r) *
      Real.exp (-(s ^ 2) / (1 - v)) := by positivity
  simp only [palmDensity, S04.areaDensity, hs, hv, hv1, hw, and_self, ite_true]
  rw [mul_assoc (ENNReal.ofReal (C * _)), ← ENNReal.ofReal_mul h1, mul_comm (ENNReal.ofReal (C * _)),
    ← ENNReal.ofReal_mul (mul_nonneg h1 h2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : Real.exp (-(s ^ 2) / v) * Real.exp (-(s ^ 2) / (1 - v)) =
      Real.exp (-(v * (1 - v))⁻¹ * s ^ (2 : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_two]
    congr 1
    field_simp
    ring
  have e2 : (v * (1 - v)) ^ (-1 - r) = v ^ (-1 - r) * (1 - v) ^ (-1 - r) :=
    Real.mul_rpow hv.le hw.le
  have e3 : s ^ (2 * r - 3 + p) = s ^ p * (s ^ (2 * r) * s ^ (2 * r) * s ^ (-2 * r - 3)) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  rw [← e1, e2, e3]
  field_simp

/-- The perimeter is integrated out: a multiple of a power of `v (1 - v)`. -/
theorem radial_integral {r C p v : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hp : 1 < r + p / 2)
    (hv : 0 < v) (hv1 : v < 1) :
    ∫⁻ s, ENNReal.ofReal (s ^ p) * palmDensity r C (s, v) =
      ENNReal.ofReal (C * Real.Gamma (r + p / 2 - 1) / (2 * Real.Gamma r ^ 2) *
        (v * (1 - v)) ^ (p / 2 - 2)) := by
  have hq : 0 < v * (1 - v) := mul_pos hv (by linarith)
  have hG := Real.Gamma_pos_of_pos hr
  have h0 : ∀ s : ℝ, s ∉ Ioi 0 → ENNReal.ofReal (s ^ p) * palmDensity r C (s, v) = 0 := by
    intro s hs
    have : ¬ 0 < s := hs
    simp [palmDensity, this]
  rw [← setLIntegral_eq_of_support_subset (s := Ioi (0 : ℝ))
    (fun s hs => by by_contra h; exact hs (h0 s h))]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun s hs => density_eq hr hs hv hv1 p)]
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * r - 3 + p) (b := (v * (1 - v))⁻¹)
    two_pos (by linarith) (inv_pos.2 hq)
  have hI : 0 < ∫ x in Ioi (0 : ℝ), x ^ (2 * r - 3 + p) * Real.exp (-(v * (1 - v))⁻¹ * x ^ (2 : ℝ)) := by
    rw [hi]
    have : 0 < Real.Gamma ((2 * r - 3 + p + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have := Real.rpow_pos_of_pos (inv_pos.2 hq) (-(2 * r - 3 + p + 1) / 2)
    positivity
  have hint := (not_imp_comm.1 integral_undef hI.ne').const_mul
    (C / Real.Gamma r ^ 2 * (v * (1 - v)) ^ (-1 - r))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => by
      have := Real.rpow_pos_of_pos (show 0 < s from hs) (2 * r - 3 + p)
      positivity)), integral_const_mul, hi]
  congr 1
  rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le,
    show (2 * r - 3 + p + 1) / 2 = r + p / 2 - 1 by ring,
    show p / 2 - 2 = (-1 - r) + -(-(2 * r - 3 + p + 1) / 2) by ring, Real.rpow_add hq]
  field_simp

theorem measurable_areaDensity (r : ℝ) : Measurable (fun x : ℝ × ℝ => S04.areaDensity r x.1 x.2) := by
  unfold S04.areaDensity
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const

theorem measurable_palmDensity (r C : ℝ) : Measurable (palmDensity r C) := by
  unfold palmDensity
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  · have h2 := (measurable_areaDensity r).comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd) :
        Measurable (fun x : ℝ × ℝ => (x.1, 1 - x.2)))
    exact (Measurable.mul (by fun_prop) (measurable_areaDensity r)).mul h2

theorem measurable_separationWeight : Measurable separationWeight := by
  unfold separationWeight
  fun_prop

/-- Every integral of a power of the perimeter times a function of the area. -/
theorem separated_integral {r C p : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hp : 1 < r + p / 2)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (x.1 ^ p) * f x.2 ∂separatedParameterLaw r C =
      ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * Real.Gamma (r + p / 2 - 1) / Real.Gamma r ^ 2 *
        (v * (1 - v)) ^ (p / 2 - 1)) * f v := by
  have hd := measurable_palmDensity r C
  have hw : Measurable (fun x : ℝ × ℝ => separationWeight x.2) :=
    measurable_separationWeight.comp measurable_snd
  have hg : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal (x.1 ^ p) * f x.2) :=
    Measurable.mul (by fun_prop) (hf.comp measurable_snd)
  unfold separatedParameterLaw palmParameterLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_withDensity_eq_lintegral_mul _ hd (hw.mul hg), Measure.volume_eq_prod,
    lintegral_prod_symm _ (hd.mul (hw.mul hg)).aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · have hq : 0 < v * (1 - v) := mul_pos hv.1 (by linarith [hv.2])
    rw [indicator_of_mem hv]
    have he : ∀ s : ℝ, (palmDensity r C * ((fun x : ℝ × ℝ => separationWeight x.2) *
        fun x : ℝ × ℝ => ENNReal.ofReal (x.1 ^ p) * f x.2)) (s, v) =
        separationWeight v * f v * (ENNReal.ofReal (s ^ p) * palmDensity r C (s, v)) := by
      intro s
      simp only [Pi.mul_apply]
      ring
    have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ p) * palmDensity r C (s, v)) :=
      Measurable.mul (by fun_prop) (hd.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_congr he, lintegral_const_mul _ hm, radial_integral hr hC hp hv.1 hv.2, mul_right_comm]
    congr 1
    unfold separationWeight
    rw [← ENNReal.ofReal_mul (by nlinarith [hv.1])]
    congr 1
    rw [show p / 2 - 1 = (p / 2 - 2) + 1 by ring, Real.rpow_add_one hq.ne']
    have := Real.Gamma_pos_of_pos hr
    field_simp
  · rw [indicator_of_notMem hv]
    have : ∀ s : ℝ, palmDensity r C (s, v) = 0 := by
      intro s
      unfold palmDensity
      rw [ite_eq_right]
      rintro ⟨_, h1, h2⟩
      exact hv ⟨h1, h2⟩
    simp [this]

theorem U5_9_moments_of : S08.U5_9_moments := by
  intro r C p hr hC hp
  have hr0 : 0 < r := by linarith
  have h := separated_integral (r := r) (C := C) (p := p) hr0 hC.le (by linarith)
    (f := fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [h]
  have hp2 : 0 < p / 2 := by linarith
  have hb := ProbabilityTheory.lintegral_betaPDF_eq_one hp2 hp2
  have hG := Real.Gamma_pos_of_pos hr0
  have hG2 := Real.Gamma_pos_of_pos hp2
  have hG3 := Real.Gamma_pos_of_pos hp
  have hG4 : 0 < Real.Gamma (r + p / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hB : ProbabilityTheory.beta (p / 2) (p / 2) = Real.Gamma (p / 2) ^ 2 / Real.Gamma p := by
    rw [ProbabilityTheory.beta, add_halves, sq]
  have hBpos : 0 < Real.Gamma (p / 2) ^ 2 / Real.Gamma p := by positivity
  rw [ProbabilityTheory.lintegral_betaPDF, hB] at hb
  rw [← mul_one (ENNReal.ofReal _), ← hb, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hw : 0 < 1 - v := by linarith [hv.2]
  rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hv.1.le hw.le]
  congr 1
  field_simp

end CriticalFK.P170
