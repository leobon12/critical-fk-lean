import CriticalFK.P156Bounds
import CriticalFK.P156RawScale

/-! Scaling of the mean offspring powers. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {l : ℝ≥0} {Q Q' : Measure LifetimePath} {z : ℝ × ℝ} {p : ℝ}

/-- Scaling of the mean offspring powers. -/
theorem offspring_scale (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (hl : 0 < l)
    (hQ : F04.IsCornerTransform P z Q) (hr : ∀ᵐ v ∂Q, CornerRegular v)
    (hQ' : F04.IsCornerTransform P (dz l z) Q') (hr' : ∀ᵐ v ∂Q', CornerRegular v) (hp : 0 < p) (b : Bool) :
    ∫⁻ v, offspringPower b p v ∂Q' = ENNReal.ofReal ((l : ℝ) ^ p) * ∫⁻ v, offspringPower b p v ∂Q := by
  have := hP.1
  have hl' : (0 : ℝ) < l := hl
  rw [offspring_mean hP hz hQ hr hp, offspring_mean hP ((dz_quad hl z).2 hz) hQ' hr' hp]
  have hm : ∀ z, Measurable fun q : CadlagPath × ℝ => (Ioi (0 : ℝ)).indicator (fun s =>
      if (q.1, s.toNNReal) ∈ Al z then Kf .left (sg b) p (z + q.1.val s.toNNReal) +
        Kf .right (sg b) p (z + q.1.val s.toNNReal) else 0) q.2 := fun z =>
    (Measurable.ite (measurableSet_Al' z) (((measurable_Kf hp (abs_sg b) .left).comp
      (measurable_eval z)).add ((measurable_Kf hp (abs_sg b) .right).comp (measurable_eval z)))
        measurable_const).indicator (measurable_snd measurableSet_Ioi)
  simp only [← lintegral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  conv_lhs => rw [← raw_scale hP hl]
  rw [lintegral_map (hm _).lintegral_prod_right' (measurable_dl hl), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hl'.le _)]
  have key : ∀ w : CadlagPath, ∫⁻ s, (Ioi (0 : ℝ)).indicator (fun s =>
      if (dl hl w, s.toNNReal) ∈ Al (dz l z) then
        Kf .left (sg b) p (dz l z + (dl hl w).val s.toNNReal) +
          Kf .right (sg b) p (dz l z + (dl hl w).val s.toNNReal) else 0) s =
      ENNReal.ofReal ((l : ℝ) * (l : ℝ) ^ (p - 3)) * ∫⁻ s, (Ioi (0 : ℝ)).indicator (fun s =>
        if (w, s.toNNReal) ∈ Al z then Kf .left (sg b) p (z + w.val s.toNNReal) +
          Kf .right (sg b) p (z + w.val s.toNNReal) else 0) s := by
    intro w
    refine (lint_scale hl ((hm (dz l z)).comp (measurable_prodMk_left (x := dl hl w)))).trans ?_
    rw [ENNReal.ofReal_mul hl'.le, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    have e1 : ((l : ℝ) * s).toNNReal = l * s.toNNReal := by
      rw [Real.toNNReal_mul hl'.le, Real.toNNReal_coe]
    by_cases hs : 0 < s
    · rw [Function.comp_apply]
      simp only [indicator_of_mem (show (l : ℝ) * s ∈ Ioi (0 : ℝ) from mul_pos hl' hs),
        indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), e1, Al_scale, dl_val, Kf_scale hl]
      split_ifs
      · rw [mul_add]
      · rw [mul_zero]
    · rw [Function.comp_apply]
      simp only [indicator_of_notMem (show (l : ℝ) * s ∉ Ioi (0 : ℝ) from
        fun h => hs ((mul_pos_iff_of_pos_left hl').1 h)),
        indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), mul_zero]
  simp only [key]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [dz]
  rw [show p - 3 = p - (3 : ℕ) by norm_num, Real.rpow_sub_natCast hl'.ne']
  field_simp

end CriticalFK.P156
