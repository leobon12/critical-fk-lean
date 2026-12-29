import CriticalFK.P1870Bridge

/-! P1870: the path with Lebesgue height and position of its maximum, seen from a fixed time, as an identity of measures
(variance one; `P35.peakM_eq` has variance two). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open MoT MoT.S04L1 MoT.S24N8A MoT.Pf.S24_N7 CriticalFK.P35

/-- Lebesgue height in `S`, Lebesgue position. -/
def pathOn (S : Set ℝ) : Measure C(ℝ, ℝ) :=
  (((volume.restrict S).prod (volume : Measure ℝ)).prod twoSided).map
    fun q => shiftC q.1.2 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.1)

theorem measurable_pathArg : Measurable fun q : (ℝ × ℝ) × TwoSided =>
    shiftC q.1.2 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.1) := by
  have h : Measurable fun q : (ℝ × ℝ) × TwoSided => P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.1 :=
    ContinuousMap.measurable_iff_eval.2 fun t =>
      ((continuous_eval_const t).measurable.comp ((P50.measurable_shapePath 0).comp measurable_snd)).add measurable_fst.fst
  exact MoT.S24N8A.measurable_shift2.comp (h.prodMk measurable_fst.snd)

theorem lintegral_three {γ : Type*} [MeasurableSpace γ] (μ : Measure ℝ) [SFinite μ] (ρ : Measure γ) [SFinite ρ]
    {F : (ℝ × ℝ) × γ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂((μ.prod (volume : Measure ℝ)).prod ρ) = ∫⁻ m, (∫⁻ s : ℝ, ∫⁻ b, F ((m, s), b) ∂ρ) ∂μ := by
  rw [lintegral_prod _ hF.aemeasurable]
  have h : Measurable fun p : ℝ × ℝ => ∫⁻ b, F (p, b) ∂ρ := hF.lintegral_prod_right'
  rw [lintegral_prod _ h.aemeasurable]

theorem lintegral_pathOn (S : Set ℝ) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂pathOn S = ∫⁻ m in S, ∫⁻ s : ℝ, ∫⁻ b, G (shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m)) ∂twoSided := by
  rw [pathOn, lintegral_map hG measurable_pathArg]
  have h : Measurable fun q : (ℝ × ℝ) × TwoSided => G (shiftC q.1.2 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.1)) :=
    hG.comp measurable_pathArg
  exact lintegral_three (volume.restrict S) twoSided h

/-- Change of scale on a measurable set. -/
theorem lintegral_scale {a : ℝ} (ha : 0 < a) {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (h : ∀ m, m * a ∈ S' ↔ m ∈ S) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in S', F y = ENNReal.ofReal a * ∫⁻ m in S, F (m * a) := by
  rw [← lintegral_indicator hS', ← lintegral_indicator hS, ← lintegral_affine ha.ne' 0 (hF.indicator hS'), abs_of_pos ha]
  congr 1
  refine lintegral_congr fun m => ?_
  rw [zero_add]
  by_cases hm : m ∈ S
  · rw [indicator_of_mem hm, indicator_of_mem ((h m).2 hm)]
  · rw [indicator_of_notMem hm, indicator_of_notMem (mt (h m).1 hm)]

/-- The path below `B` seen from the time `-T`. -/
theorem base_eq (B : ℝ) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂pathOn (Iio B) = 2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal r *
      ∫⁻ z, G (shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2))) ∂V3.prod V3 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 ≠ 0 := h2.ne'
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set f : C(ℝ, ℝ) → C(ℝ, ℝ) := fun X => shiftC T ((√2)⁻¹ • X) with hf
  have mf : Measurable f := (measurable_shiftR T).comp (measurable_smulC _)
  have mGf : Measurable fun X => G (f X) := hG.comp mf
  have mp := measurable_peakArg 0
  -- the side of the maximum
  have L : ∫⁻ X, G (f X) ∂peakM (√2 * B) = ENNReal.ofReal √2 * ∫⁻ X, G X ∂pathOn (Iio B) := by
    have mq : Measurable fun q : (ℝ × ℝ) × TwoSided => G (f (shiftC q.1.2 (pth 0 (q.2, q.1.1)))) := mGf.comp mp
    rw [peakM, lintegral_map mGf mp, lintegral_three _ _ mq, lintegral_pathOn _ hG]
    have mI : Measurable fun h : ℝ => ∫⁻ s : ℝ, ∫⁻ b, G (f (shiftC s (pth 0 (b, h)))) ∂twoSided := by
      have a1 : Measurable fun p : ℝ × ℝ => ∫⁻ b, G (f (shiftC p.2 (pth 0 (b, p.1)))) ∂twoSided :=
        (mGf.comp mp).lintegral_prod_right'
      exact a1.lintegral_prod_right'
    rw [lintegral_scale h2 (S := Iio B) measurableSet_Iio measurableSet_Iio (fun m => by
      rw [mem_Iio, mem_Iio, mul_comm m]; exact mul_lt_mul_iff_right₀ h2) mI]
    congr 1
    refine lintegral_congr fun m => ?_
    rw [← lintegral_add_left_eq_self (fun s => ∫⁻ b, G (shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m)) ∂twoSided) (T : ℝ)]
    refine lintegral_congr fun s => lintegral_congr fun b => congrArg G ?_
    ext t
    change (√2)⁻¹ * pth 0 (b, m * √2) (t + T + s) = (√2)⁻¹ * pth (√2 * 0) (b, 0) (t + (T + s)) + m
    rw [mul_zero, pth_apply, pth_apply, show t + (T + s) = t + T + s by ring]
    field_simp; ring
  -- the side of the fixed time
  have mV : Measurable fun q : ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => G (f (depth (√2 * B) (basePair q))) :=
    mGf.comp ((measurable_depth _).comp measurable_basePair)
  have R : ∫⁻ X, G (f X) ∂baseM (√2 * B) = ENNReal.ofReal √2 * (2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal r *
      ∫⁻ z, G (shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2))) ∂V3.prod V3) := by
    have hw : Measurable fun y : ℝ => ENNReal.ofReal y * ENNReal.ofReal y :=
      ENNReal.measurable_ofReal.mul ENNReal.measurable_ofReal
    have mZ : Measurable fun y : ℝ => ∫⁻ z, G (f (depth (√2 * B) (basePair (y, z)))) ∂V3.prod V3 := mV.lintegral_prod_right'
    have mD : Measurable fun q => depth (√2 * B) (basePair q) := (measurable_depth _).comp measurable_basePair
    rw [baseM, lintegral_map mGf mD, lintegral_prod _ mV.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hw mZ,
      lintegral_scale h2 (S := Ioi 0) measurableSet_Ioi measurableSet_Ioi (fun m => mul_pos_iff_of_pos_right h2) (hw.mul mZ)]
    congr 1
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    change ENNReal.ofReal (r * √2) * ENNReal.ofReal (r * √2) * _ = _
    have e1 : ENNReal.ofReal (r * √2) * ENNReal.ofReal (r * √2) = 2 * (ENNReal.ofReal r * ENNReal.ofReal r) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr0.le,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; linear_combination r * r * hs2
    rw [e1, mul_assoc]
    congr 2
    refine lintegral_congr fun z => congrArg G ?_
    have hr' : (r * √2) / √2 = r := mul_div_cancel_right₀ _ h2'
    ext t
    change (√2)⁻¹ * depth (√2 * B) (√2 • fullPath (axis ((r * √2) / √2)) z.1, √2 • fullPath (axis ((r * √2) / √2)) z.2) (t + T) = _
    rw [hr']
    change (√2)⁻¹ * (√2 * B - (√2 * _ + √2 * _ - √2 * _)) = B - (_ + _ - _)
    field_simp
  rw [peakM_eq, R] at L
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top).1 L).symm

end CriticalFK.P1870
