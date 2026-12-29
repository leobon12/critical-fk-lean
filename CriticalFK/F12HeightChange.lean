import CriticalFK.S01StatementsCylinder
import CriticalFK.F12Tilt

/-! The height-to-area substitution, without a moment assumption. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.F12

theorem height_area_density {d γ a : ℝ} (hd : 0 < d) (hγ : 0 < γ) (m : ℝ) :
    Real.exp (-2 * a * m) =
      d * (γ * Real.exp (γ * m)) *
        (d ^ (2 * a / γ) * ((d * Real.exp (γ * m)) ^ (-1 - 2 * a / γ) / γ)) := by
  rw [Real.mul_rpow hd.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hpow : d * (d ^ (2 * a / γ) * d ^ (-1 - 2 * a / γ)) = 1 := by
    rw [← Real.rpow_add hd, show 2 * a / γ + (-1 - 2 * a / γ) = -1 by ring,
      Real.rpow_neg_one, mul_inv_cancel₀ hd.ne']
  have hexp : Real.exp (γ * m) * Real.exp (γ * m * (-1 - 2 * a / γ)) =
      Real.exp (-2 * a * m) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc _ = (d * (d ^ (2 * a / γ) * d ^ (-1 - 2 * a / γ))) *
        (Real.exp (γ * m) * Real.exp (γ * m * (-1 - 2 * a / γ))) := by
          rw [hpow, hexp, one_mul]
    _ = _ := by field_simp

theorem height_area_lintegral {d γ a : ℝ} (hd : 0 < d) (hγ : 0 < γ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ m, f (Real.exp (γ * m) * d) ∂S01.heightIntensity a) =
      ENNReal.ofReal (d ^ (2 * a / γ)) *
        ∫⁻ v, f v ∂S01.areaIntensity γ (2 * a / γ) := by
  have hm : Measurable (fun m : ℝ => f (Real.exp (γ * m) * d)) := by fun_prop
  have hw : Measurable (fun v : ℝ => ENNReal.ofReal (v ^ (-1 - 2 * a / γ) / γ)) := by
    fun_prop
  rw [S01.heightIntensity, S01.areaIntensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm,
    lintegral_withDensity_eq_lintegral_mul _ hw hf,
    ← lintegral_const_mul _ (hw.mul hf), MoT.S04C3.change hd hγ]
  apply lintegral_congr
  intro m
  simp only [Pi.mul_apply]
  rw [height_area_density hd hγ m, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  simp only [mul_comm (Real.exp (γ * m)) d]
  ring

theorem height_area_product {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Ω → ℝ} {γ a : ℝ}
    (hA : Measurable A) (hpos : ∀ᵐ ω ∂P, 0 < A ω) (hγ : 0 < γ) :
    ((P.prod (S01.heightIntensity a)).map
      (fun x => (x.1, Real.exp (γ * x.2) * A x.1))) =
      (P.withDensity (fun ω => ENNReal.ofReal (A ω ^ (2 * a / γ)))).prod
        (S01.areaIntensity γ (2 * a / γ)) := by
  have hm : Measurable (fun x : Ω × ℝ => (x.1, Real.exp (γ * x.2) * A x.1)) := by
    fun_prop
  have hw : Measurable (fun ω => ENNReal.ofReal (A ω ^ (2 * a / γ))) := by fun_prop
  have : SFinite (S01.heightIntensity a) := by unfold S01.heightIntensity; infer_instance
  have : SFinite (S01.areaIntensity γ (2 * a / γ)) := by
    unfold S01.areaIntensity; infer_instance
  ext s hs
  have hi : Measurable (s.indicator (1 : Ω × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  have hmi : Measurable (fun x : Ω × ℝ =>
      s.indicator (1 : Ω × ℝ → ℝ≥0∞) (x.1, Real.exp (γ * x.2) * A x.1)) := hi.comp hm
  rw [← lintegral_indicator_one hs, lintegral_map hi hm,
    lintegral_prod _ hmi.aemeasurable,
    ← lintegral_indicator_one hs, lintegral_prod _ hi.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hi.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [hpos] with ω hω
  exact height_area_lintegral hω hγ (hi.comp measurable_prodMk_left)

end CriticalFK.F12
