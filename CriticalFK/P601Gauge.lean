import CriticalFK.S49Statements1
import CriticalFK.P90InverseGamma

/-! P601: the finite, positive gauge of the area-marked disk. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P601
open S49

def gaugeDensity (l v : ℝ) : ℝ≥0∞ :=
  (1 + ENNReal.ofReal v)⁻¹ * ENNReal.ofReal v * S04.areaDensity 1 l v

theorem measurable_gaugeDensity (l : ℝ) : Measurable (gaugeDensity l) :=
  ((measurable_const.add measurable_id.ennreal_ofReal).inv.mul
    measurable_id.ennreal_ofReal).mul (P90.measurable_areaDensity 1 l)

theorem gaugeDensity_le (l v : ℝ) : gaugeDensity l v ≤ S04.areaDensity 1 l v := by
  have hv : ENNReal.ofReal v ≤ 1 + ENNReal.ofReal v := le_add_self
  have hn : 1 + ENNReal.ofReal v ≠ 0 := by positivity
  have ht : 1 + ENNReal.ofReal v ≠ ⊤ := by finiteness
  have h : (1 + ENNReal.ofReal v)⁻¹ * ENNReal.ofReal v ≤ 1 := by
    calc
      _ ≤ (1 + ENNReal.ofReal v)⁻¹ * (1 + ENNReal.ofReal v) := mul_le_mul_right hv _
      _ = 1 := ENNReal.inv_mul_cancel hn ht
  simpa only [gaugeDensity, one_mul] using
    mul_le_mul_left h (S04.areaDensity 1 l v)

theorem gaugeDensity_formula (l : ℝ) {v : ℝ} (hv : 0 < v) :
    gaugeDensity l v = ENNReal.ofReal
      (l ^ 2 / (v * (1 + v)) * Real.exp (-(l ^ 2) / v)) := by
  have hp : v ^ (-1 - (1 : ℝ)) = (v ^ 2)⁻¹ := by
    rw [show -1 - (1 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hv.le,
      Real.rpow_two]
  rw [gaugeDensity, S04.areaDensity, ite_eq_left hv, Real.Gamma_one, mul_one,
    Real.rpow_two, div_one, hp, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hv.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem gauge_integral (h : S49.E1_marks) {l : ℝ} (hl : 0 < l) :
    gaugeMass l = ∫⁻ v, gaugeDensity l v := by
  have H := h l hl
  have mf : Measurable fun v : ℝ => (1 + ENNReal.ofReal v)⁻¹ := by fun_prop
  unfold gaugeMass
  calc
    _ = ∫⁻ x, (1 + ENNReal.ofReal (mass 2 x).toReal)⁻¹ ∂discLaw 2 l := by
      apply lintegral_congr_ae
      filter_upwards [H.2.1] with x hx
      rw [ENNReal.ofReal_toReal hx.2.2.ne]
      rfl
    _ = ∫⁻ v, (1 + ENNReal.ofReal v)⁻¹
        ∂(discLaw 2 l).map (fun x => (mass 2 x).toReal) :=
      (lintegral_map' mf.aemeasurable H.2.2.1).symm
    _ = ∫⁻ v, gaugeDensity l v := by
      rw [H.2.2.2.1]
      have md : Measurable (fun v : ℝ => ENNReal.ofReal v * S04.areaDensity 1 l v) :=
        measurable_id.ennreal_ofReal.mul (P90.measurable_areaDensity 1 l)
      rw [lintegral_withDensity_eq_lintegral_mul _ md mf]
      apply lintegral_congr
      intro v
      simp only [gaugeDensity, Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm]

theorem gauge_of_marks (h : CriticalFK.S49.E1_marks) : CriticalFK.S49.E1_gauge := by
  intro l hl
  rw [gauge_integral h hl]
  have hp : 0 < ∫⁻ v, gaugeDensity l v := by
    rw [lintegral_pos_iff_support (measurable_gaugeDensity l)]
    apply lt_of_lt_of_le (show (0 : ℝ≥0∞) < volume (Ioo (1 : ℝ) 2) by
      simp [Real.volume_Ioo])
    apply measure_mono
    intro v hv
    have hv0 : 0 < v := lt_trans zero_lt_one hv.1
    rw [Function.mem_support, gaugeDensity_formula l hv0]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hf : ∫⁻ v, gaugeDensity l v < ⊤ := by
    have H := (P90.areaLaw_probability (r := 1) zero_lt_one hl).measure_univ
    rw [S04.diskAreaLaw, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at H
    exact (lintegral_mono (gaugeDensity_le l)).trans_lt (H ▸ ENNReal.one_lt_top)
  refine ⟨hp, hf, ?_⟩
  calc
    _ = ∫⁻ v in Ioi (0 : ℝ), gaugeDensity l v := by
      apply (setLIntegral_eq_of_support_subset ?_).symm
      intro v hv
      by_contra hn
      have hn' : ¬ 0 < v := hn
      exact hv (by simp [gaugeDensity, S04.areaDensity, hn'])
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun v hv =>
      gaugeDensity_formula l hv

#print axioms gauge_of_marks
end CriticalFK.P601
