import CriticalFK.P163WeakTransfer

/-! Varying bounded tests for finite measures (P163 has probability measures). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P564

theorem mass_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (hw : S03.WeakLimit μ ν) :
    Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) := by
  simpa using hw.2.2 (BoundedContinuousFunction.const E (1:ℝ))

theorem finite_varying {E : Type*} [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (hw : S03.WeakLimit μ ν)
    {f : ℕ → E → ℝ} {g : E → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (C : ℝ) (hb : ∀ n x, ‖f n x‖ ≤ C)
    (hc : ∀ᵐ x ∂ν, ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => f n (y n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hfin := hw.1
  have hν := hw.2.1
  have hm := mass_tendsto hw
  by_cases h0 : ν = 0
  · subst h0
    simp only [integral_zero_measure]
    have h1 : Tendsto (fun n => C * (μ n).real univ) atTop (𝓝 0) := by
      simpa using hm.const_mul C
    exact squeeze_zero_norm (fun n => norm_integral_le_of_norm_le_const (.of_forall (hb n))) h1
  have hM : 0 < ν.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 h0) (measure_ne_top ν _)
  -- normalized laws; the (finitely many) zero measures are replaced
  let ν' : Measure E := (ν univ)⁻¹ • ν
  have hν0 : NeZero ν := ⟨h0⟩
  have hν' : IsProbabilityMeasure ν' := inferInstance
  let μ' : ℕ → Measure E := fun n => if μ n = 0 then ν' else (μ n univ)⁻¹ • μ n
  have hμ' : ∀ n, IsProbabilityMeasure (μ' n) := by
    intro n
    by_cases h : μ n = 0
    · simpa [μ', h] using hν'
    · have : NeZero (μ n) := ⟨h⟩
      simp only [μ', h, ite_false]
      infer_instance
  have hne : ∀ᶠ n in atTop, μ n ≠ 0 := by
    filter_upwards [hm.eventually (lt_mem_nhds hM)] with n hn h
    simp [h] at hn
  have key : ∀ F : ℕ → E → ℝ, ∀ᶠ n in atTop,
      ∫ x, F n x ∂μ' n = ((μ n).real univ)⁻¹ * ∫ x, F n x ∂μ n := by
    intro F
    filter_upwards [hne] with n hn
    simp only [μ', hn, ite_false, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    rfl
  have key' : ∀ F : E → ℝ, ∫ x, F x ∂ν' = (ν.real univ)⁻¹ * ∫ x, F x ∂ν := by
    intro F
    simp only [ν', integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    rfl
  have hw' : S03.WeakLimit μ' ν' := by
    refine ⟨fun n => inferInstance, inferInstance, fun φ => ?_⟩
    rw [key']
    exact ((hm.inv₀ hM.ne').mul (hw.2.2 φ)).congr'
      ((key fun _ => φ).mono fun n hn => hn.symm)
  have hac : ν' ≪ ν := Measure.smul_absolutelyContinuous
  have ht := P163.weak_bounded_varying hw' hf hg C hb (hac.ae_le hc)
  rw [key'] at ht
  have ht2 := hm.mul (ht.congr' (key f))
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at ht2
  refine ht2.congr' ?_
  filter_upwards [hm.eventually (lt_mem_nhds hM)] with n hn
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

#print axioms finite_varying
end CriticalFK.P564
