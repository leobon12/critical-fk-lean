import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P13

lemma inverse_square_tail (u : ℝ) (hu : 0 < u) :
    (∫⁻ t : ℝ in Ioi u, ENNReal.ofReal (1 / t ^ 2)) = ENNReal.ofReal (1 / u) := by
  have he : (fun t : ℝ => 1 / t ^ 2) = fun t => t ^ (-2 : ℝ) := by
    funext t
    simp
  simp_rw [show ∀ t : ℝ, 1 / t ^ 2 = t ^ (-2 : ℝ) from congrFun he]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hu)]
  · rw [integral_Ioi_rpow_of_lt (by norm_num) hu]
    norm_num [Real.rpow_neg_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hu.trans ht).le _

lemma time_tail_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (X : Ω → ℝ) (hX : Measurable X) (hpos : ∀ ω, 0 < X ω)
    (hint : Integrable (fun ω => X ω ^ 2) P) (ε : ℝ) (hε : 0 < ε) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (1 / t ^ 2) *
      ∫⁻ ω, if ε < Real.sqrt t * X ω then (1 : ℝ≥0∞) else 0 ∂P) < ⊤ := by
  let G : ℝ × Ω → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 / p.1 ^ 2) * if ε < Real.sqrt p.1 * X p.2 then 1 else 0
  have hG : Measurable G := by
    apply Measurable.mul (by fun_prop)
    exact Measurable.ite (measurableSet_lt measurable_const
      (measurable_fst.sqrt |>.mul (hX.comp measurable_snd)))
      measurable_const measurable_const
  have he (t : ℝ) : ENNReal.ofReal (1 / t ^ 2) *
      (∫⁻ ω, if ε < Real.sqrt t * X ω then (1 : ℝ≥0∞) else 0 ∂P) =
        ∫⁻ ω, G (t, ω) ∂P := by
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  have hb (ω : Ω) : (∫⁻ t : ℝ in Ioi 0, G (t, ω)) ≤
      ENNReal.ofReal (X ω ^ 2 / ε ^ 2) := by
    let u := (ε / X ω) ^ 2
    have hu : 0 < u := sq_pos_of_pos (div_pos hε (hpos ω))
    have hle : (∫⁻ t : ℝ in Ioi 0, G (t, ω)) ≤
        ∫⁻ t : ℝ in Ioi 0, (Ioi u).indicator (fun t => ENNReal.ofReal (1 / t ^ 2)) t := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      dsimp [G]
      split_ifs with h
      · rw [mul_one, indicator_of_mem]
        apply (div_lt_iff₀ (hpos ω)).mpr at h
        change (ε / X ω) ^ 2 < t
        nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t, div_pos hε (hpos ω)]
      · simp only [mul_zero]
        exact bot_le
    calc _ ≤ _ := hle
      _ = ∫⁻ t : ℝ in Ioi u, ENNReal.ofReal (1 / t ^ 2) := by
        rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        rw [inter_eq_left.mpr (Ioi_subset_Ioi hu.le)]
      _ = _ := by
        rw [inverse_square_tail u hu]
        congr 1
        dsimp [u]
        field_simp
  apply lt_of_le_of_lt (lintegral_mono hb)
  exact (hint.div_const (ε ^ 2)).lintegral_lt_top

end CriticalFK.P13
