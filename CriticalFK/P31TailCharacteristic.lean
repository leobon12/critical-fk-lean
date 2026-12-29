import CriticalFK.P31SymmetricPhase
import CriticalFK.P31CompoundWindows
import CriticalFK.P31JumpBands

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma positive_tail_integral (ν : Measure JumpSpace) {I : Set ℝ≥0}
    (hI : MeasurableSet I) (δ : ℝ) :
    (∫⁻ z in I ×ˢ {x : ℝ | δ < |x|}, ENNReal.ofReal z.2 ∂ν) =
      ∫⁻ z in I ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂ν := by
  rw [← lintegral_indicator (hI.prod (measurableSet_lt measurable_const measurable_abs)),
    ← lintegral_indicator (hI.prod measurableSet_Ioi)]
  apply lintegral_congr
  intro z
  by_cases hx : 0 < z.2
  · have he : z ∈ I ×ˢ {x : ℝ | δ < |x|} ↔ z ∈ I ×ˢ Ioi δ := by
      change (z.1 ∈ I ∧ δ < |z.2|) ↔ (z.1 ∈ I ∧ δ < z.2)
      rw [abs_of_pos hx]
    by_cases hz : z ∈ I ×ˢ Ioi δ
    · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz (he.mp h)), indicator_of_notMem hz]
  · simp [Set.indicator, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx)]

lemma negative_tail_integral (ν : Measure JumpSpace) {I : Set ℝ≥0}
    (hI : MeasurableSet I) (δ : ℝ) :
    (∫⁻ z in I ×ˢ {x : ℝ | δ < |x|}, ENNReal.ofReal (-z.2) ∂ν) =
      ∫⁻ z in I ×ˢ Iio (-δ), ENNReal.ofReal (-z.2) ∂ν := by
  rw [← lintegral_indicator (hI.prod (measurableSet_lt measurable_const measurable_abs)),
    ← lintegral_indicator (hI.prod measurableSet_Iio)]
  apply lintegral_congr
  intro z
  by_cases hx : z.2 < 0
  · have he : z ∈ I ×ˢ {x : ℝ | δ < |x|} ↔ z ∈ I ×ˢ Iio (-δ) := by
      change (z.1 ∈ I ∧ δ < |z.2|) ↔ (z.1 ∈ I ∧ z.2 < -δ)
      rw [abs_of_neg hx]
      constructor <;> rintro ⟨hi, hx⟩ <;> exact ⟨hi, by linarith⟩
    by_cases hz : z ∈ I ×ˢ Iio (-δ)
    · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz (he.mp h)), indicator_of_notMem hz]
  · simp [Set.indicator, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_of_not_gt hx))]

lemma tail_poissonSum (ν : Measure JumpSpace) (δ : ℝ) (t : ℝ≥0) :
    poissonSum Prod.snd (ν.restrict (Ioc 0 t ×ˢ {x : ℝ | δ < |x|})) =
      cutoffSum ν δ t := by
  unfold poissonSum cutoffSum
  rw [positive_tail_integral _ measurableSet_Ioc, negative_tail_integral _ measurableSet_Ioc]

lemma integral_window_snd_complex {μ : Measure ℝ} [SigmaFinite μ]
    {f : ℝ → ℂ} (hf : Integrable f μ) (s t : ℝ≥0) :
    (∫ z in Ioc s t ×ˢ univ, f z.2 ∂MoT.Lev.leb.prod μ) =
      (((t - s : ℝ≥0) : ℝ) : ℂ) * ∫ x, f x ∂μ := by
  letI := finite_time_window s t
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ (hf.comp_snd _)]
  simp only [Prod.snd]
  rw [integral_const]
  change ((MoT.Lev.leb.restrict (Ioc s t)) univ).toReal • _ = _
  rw [Measure.restrict_apply_univ, MoT.Pf.S27_F1.leb_Ioc, ENNReal.coe_toReal,
    Complex.real_smul]

lemma levy_tail_reflection (c r δ : ℝ) :
    ((levyMeasure c r false).restrict {x : ℝ | δ < |x|}).map (fun x => -x) =
      (levyMeasure c r false).restrict {x : ℝ | δ < |x|} := by
  have hs : (fun x : ℝ => -x) ⁻¹' {x : ℝ | δ < |x|} = {x : ℝ | δ < |x|} := by
    ext x
    simp
  have h := Measure.restrict_map (μ := levyMeasure c r false) measurable_neg
    (measurableSet_lt measurable_const measurable_abs : MeasurableSet {x : ℝ | δ < |x|})
  rw [hs, levy_reflection] at h
  exact h.symm

lemma finite_levy_tail {c δ : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hδ : 0 < δ) : IsFiniteMeasure ((levyMeasure c r skew).restrict {x : ℝ | δ < |x|}) := by
  constructor
  rw [Measure.restrict_apply_univ, levy_tail_mass hc r skew hδ]
  exact ENNReal.ofReal_lt_top

theorem cutoff_characteristic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {c δ : ℝ}
    (hc : 0 ≤ c) (r : Index) (hδ : 0 < δ)
    (hN : MoT.Lev.IsPoisson N (intensity c r false) P) (hm : Measurable N)
    (t : ℝ≥0) (ξ : ℝ) :
    (∫ ω, Complex.exp (((ξ * cutoffSum (N ω) δ t : ℝ) : ℂ) * Complex.I) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) *
        ((∫ x in {x : ℝ | δ < |x|}, 1 - Real.cos (ξ * x) ∂levyMeasure c r false : ℝ) : ℂ)) := by
  let A : Set ℝ := {x | δ < |x|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_abs
  letI := finite_levy_tail hc r false hδ
  letI := finite_time_window 0 t
  have hM : IsFiniteMeasure ((intensity c r false).restrict (Ioc 0 t ×ˢ A)) := by
    rw [intensity, ← Measure.prod_restrict]
    infer_instance
  have h := poisson_characteristic_finite
    (MoT.POIA.isPoisson_restrict hN (A := Ioc 0 t ×ˢ A) (measurableSet_Ioc.prod hA))
    ((measurable_restrict_measure (measurableSet_Ioc.prod hA)).comp hm)
    (f := fun z => ξ * z.2) (by fun_prop)
  simp only [Function.comp_apply, poissonSum_mul measurable_snd, A, tail_poissonSum] at h
  rw [h]
  congr 1
  change (∫ z in Ioc 0 t ×ˢ A, Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) - 1
    ∂MoT.Lev.leb.prod (levyMeasure c r false)) = _
  rw [← Measure.prod_restrict]
  have hi : Integrable (fun x => Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1)
      ((levyMeasure c r false).restrict A) :=
    (integrable_phase (by fun_prop)).sub (integrable_const _)
  rw [integral_prod _ (hi.comp_snd _)]
  simp only [Prod.snd]
  dsimp only [A]
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, MoT.Pf.S27_F1.leb_Ioc,
    tsub_zero, ENNReal.coe_toReal, Complex.real_smul,
    symmetric_phase_integral (levy_tail_reflection c r δ) ξ]
  ring

end CriticalFK.P31
