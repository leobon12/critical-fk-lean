import CriticalFK.P495Plan

/-! Gap 7 of the plan of P495: couplings of the normalized restrictions of a finite
measure to a measurable set and to its complement, with one common second marginal,
mix to a coupling of the normalized measure. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CriticalFK.P748
open S09

variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

/-- If a normalized restriction is the marginal of a probability, its mass is not zero. -/
theorem mass_ne_zero {μ : Measure E} {A : Set E} {Q : Measure (E × F)}
    [IsProbabilityMeasure Q] (h : Q.map Prod.fst = normalizedFinite (μ.restrict A)) :
    μ A ≠ 0 := by
  intro h0
  have h1 : (Q.map Prod.fst) univ = 1 := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
  rw [h, Measure.restrict_eq_zero.2 h0, normalizedFinite_zero] at h1
  simp at h1

/-- Multiplying by the mass undoes the normalization. -/
theorem mass_smul_normalized {μ : Measure E} [IsFiniteMeasure μ] {A : Set E} (h : μ A ≠ 0) :
    μ A • normalizedFinite (μ.restrict A) = μ.restrict A := by
  rw [normalizedFinite, Measure.restrict_apply_univ, smul_smul,
    ENNReal.mul_inv_cancel h (measure_ne_top μ A), one_smul]

theorem Gap7_of : CriticalFK.P495.Gap7 := by
  intro E F _ _ _ μ hμ ν A hA ε p h₁ h₂
  obtain ⟨Q₁, hQ₁, hf₁, hs₁, hb₁⟩ := h₁
  obtain ⟨Q₂, hQ₂, hf₂, hs₂, hb₂⟩ := h₂
  have ha := mass_ne_zero hf₁
  have hc := mass_ne_zero hf₂
  have hsum : μ A + μ Aᶜ = μ univ := measure_add_measure_compl hA
  have hu : μ univ ≠ 0 := fun h => ha (measure_mono_null (subset_univ A) h)
  have hone : (μ univ)⁻¹ * (μ A + μ Aᶜ) = 1 := by
    rw [hsum, ENNReal.inv_mul_cancel hu (measure_ne_top μ univ)]
  refine ⟨(μ univ)⁻¹ • (μ A • Q₁ + μ Aᶜ • Q₂), ⟨?_⟩, ?_, ?_, ?_⟩
  · simpa only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, measure_univ, mul_one]
      using hone
  · rw [Measure.map_smul, Measure.map_add _ _ measurable_fst, Measure.map_smul,
      Measure.map_smul, hf₁, hf₂, mass_smul_normalized ha, mass_smul_normalized hc,
      Measure.restrict_add_restrict_compl hA, normalizedFinite]
    all_goals exact measurable_fst.aemeasurable
  · rw [Measure.map_smul, Measure.map_add _ _ measurable_snd, Measure.map_smul,
      Measure.map_smul, hs₁, hs₂, ← add_smul, smul_smul, hone, one_smul]
    all_goals exact measurable_snd.aemeasurable
  · simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc _ ≤ (μ univ)⁻¹ * (μ A * ENNReal.ofReal ε + μ Aᶜ * ENNReal.ofReal ε) := by gcongr
      _ = ENNReal.ofReal ε := by rw [← add_mul, ← mul_assoc, hone, one_mul]

#print axioms Gap7_of
end CriticalFK.P748
