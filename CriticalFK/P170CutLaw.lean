import CriticalFK.P170Cut

/-! P170: from the cut identity to the exact law of the side areas. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P170
open S08 ST3

theorem measurable_closureExtension (e : SphereClosureMap) : Measurable (closureExtension e) := by
  unfold closureExtension
  exact Measurable.dite (s := Metric.closedBall (0 : ℂ) 1) e.continuous.measurable
    measurable_const Metric.isClosed_closedBall.measurableSet

theorem interiorCut_area {γ : ℝ} {x : PalmPoint} {b : Bool} {d : S04.DiskState}
    {e : SphereClosureMap} (h : InteriorCut γ x b d e) :
    sideArea (x.1, x.2.1, b) = diskArea d := by
  obtain ⟨M, φ, -, -, -, -, -, -, -, h⟩ := h
  have := congrArg (fun μ => (μ univ).toReal) h
  rw [Measure.map_apply (measurable_closureExtension e) MeasurableSet.univ] at this
  simpa [sideArea, diskArea, Measure.real] using this.symm

/-- Two complementary sides: areas in `(0,1)`, sum one. -/
def TwoSided (x : PalmPoint) : Prop :=
  (0 < sideArea x ∧ sideArea x < 1) ∧ sideArea (x.1, x.2.1, !x.2.2) = 1 - sideArea x

theorem measurableSet_twoSided : MeasurableSet {x | TwoSided x} := by
  have h := measurable_sideArea
  have h' : Measurable fun x : PalmPoint => sideArea (x.1, x.2.1, !x.2.2) :=
    h.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_of_countable (fun b : Bool => !b)).comp measurable_snd.snd)))
  exact ((measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)).inter
    (measurableSet_eq_fun h' (measurable_const.sub h))

variable {γ C : ℝ} {P : Measure ST2.State} {ν νd : Measure LoopCollection}

theorem kernel_ok [IsProbabilityMeasure νd] (h : CutIdentity γ C P ν νd)
    (h0 : decoratedLoopPalm P ν ≠ 0) : IsDiskAreaKernel γ (diskAreaKernel γ) := by
  refine (kernel_cases γ).resolve_right fun hz => h0 ?_
  obtain ⟨J, h1, h2, -, h3, h4⟩ := h
  have hq : quantumPairLaw γ C = 0 := by
    unfold quantumPairLaw matchedPairLaw
    rw [hz]
    ext A hA
    simp only [Measure.zero_prod, Measure.map_zero]
    exact (Measure.bind_apply hA measurable_const.aemeasurable).trans (by simp)
  have : J = 0 := by
    rw [← Measure.map_eq_zero_iff h4, h2, decoratedPairLaw, hq, Measure.zero_prod]
  rw [← h1, this, Measure.map_zero]

theorem cut_law [IsProbabilityMeasure νd] (hr0 : 0 < S04.shape γ) (h : CutIdentity γ C P ν νd)
    (h0 : decoratedLoopPalm P ν ≠ 0) :
    (loopPalm P ν).map sideArea = (palmParameterLaw (S04.shape γ) C).map Prod.snd ∧
      ∀ᵐ x ∂loopPalm P ν, TwoSided x := by
  have hK := kernel_ok h h0
  obtain ⟨hf, hae⟩ := quantumPair_ae (C := C) hr0 hK
  obtain ⟨J, h1, h2, hV, h3, h4⟩ := h
  have hp : IsProbabilityMeasure (Measure.pi (fun _ : Bool => νd)) := inferInstance
  have hpair : (decoratedPairLaw (quantumPairLaw γ C) νd).map Prod.fst = quantumPairLaw γ C := by
    rw [decoratedPairLaw, Measure.map_fst_prod, measure_univ, one_smul]
  have h5 : J.map (fun r => r.2.1) = quantumPairLaw γ C := by
    rw [← hpair, ← h2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h4]
    rfl
  have h6 : AEMeasurable (fun r : CutRecord => r.2.1) J :=
    (measurable_fst (α := QuantumPair) (β := Bool → LoopCollection)).comp_aemeasurable
      (f := fun r : CutRecord => (r.2.1, r.2.2.2)) h4
  have hJ : ∀ᵐ r ∂J, (0 < r.2.1.1.1 ∧ 0 < r.2.1.1.2 ∧ r.2.1.1.2 < 1) ∧
      diskArea r.2.1.2.1.1 = r.2.1.1.2 ∧ diskArea r.2.1.2.1.2 = 1 - r.2.1.1.2 := by
    rw [← h5] at hae
    exact ae_of_ae_map h6 hae
  rw [loopPalm_eq]
  constructor
  · rw [Measure.map_map measurable_sideArea measurable_forget, ← h1,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_sideArea.comp measurable_forget).aemeasurable h3, ← hf,
      Measure.map_map measurable_snd measurable_fst, ← h5,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_snd.comp measurable_fst).aemeasurable h6]
    refine Measure.map_congr ?_
    filter_upwards [hV] with r hr
    exact hr.1.2.2.2.2.1.symm
  · rw [ae_map_iff measurable_forget.aemeasurable measurableSet_twoSided, ← h1]
    refine (ae_map_iff h3 (measurable_forget measurableSet_twoSided)).2 ?_
    filter_upwards [hV, hJ] with r hr hj
    have e := hr.1.2.2.2.2.1
    have e' := interiorCut_area hr.1.2.2.2.2.2.2.1
    change TwoSided (forgetPalm r.1)
    refine ⟨⟨e ▸ hj.1.2.1, e ▸ hj.1.2.2⟩, ?_⟩
    rw [e', hj.2.2, e]

/-- Counting with the weight `2v(1-v)`, against the area law. -/
theorem separated_count [IsProbabilityMeasure νd] (hr0 : 1 < S04.shape γ) (hC : 0 ≤ C)
    (h : CutIdentity γ C P ν νd) (h0 : decoratedLoopPalm P ν ≠ 0) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    separatedPalm (loopPalm P ν) {x | sideArea x ∈ Icc ε (1 - ε)} =
      ENNReal.ofReal (C * Real.Gamma (S04.shape γ - 1) / Real.Gamma (S04.shape γ) ^ 2 *
        (2 * Real.log ((1 - ε) / ε))) := by
  set r := S04.shape γ
  obtain ⟨hl, -⟩ := cut_law (by linarith) h h0
  have hI : MeasurableSet (Icc ε (1 - ε)) := measurableSet_Icc
  have hw : Measurable fun v : ℝ => separationWeight v * (Icc ε (1 - ε)).indicator 1 v :=
    measurable_separationWeight.mul (measurable_one.indicator hI)
  have e1 : separatedPalm (loopPalm P ν) {x | sideArea x ∈ Icc ε (1 - ε)} =
      ∫⁻ v, separationWeight v * (Icc ε (1 - ε)).indicator 1 v
        ∂(loopPalm P ν).map sideArea := by
    rw [lintegral_map hw measurable_sideArea, separatedPalm,
      withDensity_apply _ (show MeasurableSet {x | sideArea x ∈ Icc ε (1 - ε)} from
        measurable_sideArea hI),
      ← lintegral_indicator (show MeasurableSet {x | sideArea x ∈ Icc ε (1 - ε)} from
        measurable_sideArea hI)]
    refine lintegral_congr fun x => ?_
    by_cases hx : sideArea x ∈ Icc ε (1 - ε)
    · rw [indicator_of_mem (by exact hx), indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (by exact hx), indicator_of_notMem hx, mul_zero]
  have e2 : ∫⁻ v, separationWeight v * (Icc ε (1 - ε)).indicator 1 v
        ∂(palmParameterLaw r C).map Prod.snd =
      ∫⁻ x, ENNReal.ofReal (x.1 ^ (0 : ℝ)) * (Icc ε (1 - ε)).indicator 1 x.2
        ∂separatedParameterLaw r C := by
    have hw1 : Measurable fun sv : ℝ × ℝ => separationWeight sv.2 :=
      measurable_separationWeight.comp measurable_snd
    have hw2 : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (x.1 ^ (0 : ℝ)) *
        (Icc ε (1 - ε)).indicator (1 : ℝ → ℝ≥0∞) x.2 :=
      (by fun_prop : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (x.1 ^ (0 : ℝ))).mul
        ((measurable_one.indicator hI).comp measurable_snd)
    rw [lintegral_map hw measurable_snd, separatedParameterLaw,
      lintegral_withDensity_eq_lintegral_mul _ hw1 hw2]
    simp
  have hsub : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun v hv => ⟨by linarith [hv.1, hε.1], by linarith [hv.2, hε.1]⟩
  set c := C * Real.Gamma (r - 1) / Real.Gamma r ^ 2
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hC (Real.Gamma_pos_of_pos (by linarith)).le) (sq_nonneg _)
  rw [e1, hl, e2, separated_integral (by linarith) hC (by linarith) (measurable_one.indicator hI)]
  have e3 : ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * Real.Gamma (r + 0 / 2 - 1) / Real.Gamma r ^ 2 *
        (v * (1 - v)) ^ ((0 : ℝ) / 2 - 1)) * (Icc ε (1 - ε)).indicator 1 v =
      ∫⁻ v in Icc ε (1 - ε), ENNReal.ofReal (c * (v⁻¹ + (1 - v)⁻¹)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hI]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Icc ε (1 - ε)
    · have h1 := hsub hv
      have h2 : (0 : ℝ) < 1 - v := by linarith [h1.2]
      rw [indicator_of_mem h1, indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, mul_one]
      congr 1
      rw [show (0 : ℝ) / 2 - 1 = -1 by norm_num, Real.rpow_neg_one, zero_div, add_zero]
      congr 1
      have := h1.1
      field_simp
      ring
    · by_cases h1 : v ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem h1, indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
      · rw [indicator_of_notMem h1, indicator_of_notMem hv]
  have hle : ε ≤ 1 - ε := by linarith [hε.2]
  have hcont : ContinuousOn (fun v : ℝ => c * (v⁻¹ + (1 - v)⁻¹)) (Icc ε (1 - ε)) := by
    refine continuousOn_const.mul ((continuousOn_id.inv₀ fun v hv => (hsub hv).1.ne').add
      ((continuousOn_const.sub continuousOn_id).inv₀ fun v hv => ?_))
    exact (sub_pos.2 (hsub hv).2).ne'
  rw [e3, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    ((ae_restrict_iff' hI).2 (ae_of_all _ fun v hv => by
      have h1 := hsub hv
      have h2 : (0 : ℝ) < 1 - v := by linarith [h1.2]
      have := h1.1
      positivity))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul]
  congr 1
  have h0 : (0 : ℝ) ∉ uIcc ε (1 - ε) := by
    rw [uIcc_of_le hle]; exact fun h => (hsub h).1.ne rfl
  have i1 : IntervalIntegrable (fun v : ℝ => v⁻¹) volume ε (1 - ε) :=
    intervalIntegral.intervalIntegrable_inv (fun v hv => fun e => h0 (e ▸ hv)) continuousOn_id
  have i2 : IntervalIntegrable (fun v : ℝ => (1 - v)⁻¹) volume ε (1 - ε) := by
    simpa using (i1.comp_sub_left 1).symm
  rw [intervalIntegral.integral_add i1 i2, integral_inv h0,
    intervalIntegral.integral_comp_sub_left (fun v => v⁻¹) 1, sub_sub_cancel, integral_inv h0]
  ring

end CriticalFK.P170
