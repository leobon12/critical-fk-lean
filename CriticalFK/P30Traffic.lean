import CriticalFK.P30Flow

/-! P30: the two final theorems on arclength and on traffic. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

theorem arclength (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun γ : {γ : Curve X // eVariationOn γ univ < ∞} => arcMeasure γ.1) ∧
    (∀ γ : Curve X, arcMeasure γ univ = eVariationOn γ univ) ∧
    (∀ (γ : Curve X) (f : C(Time, Time)), Function.Surjective f →
      (Monotone f ∨ Antitone f) → arcMeasure (γ.comp f) = arcMeasure γ) ∧
    (∀ x : X, arcMeasure (ContinuousMap.const Time x) = 0) ∧
    (∀ (A : Measure X), (∃ ρ, AdmissibleDensity A ρ) → extremalLength A ∅ = ∞) ∧
    (∀ (A : Measure X) (Γ Δ : Set (Curve X)), Γ ⊆ Δ →
      extremalLength A Δ ≤ extremalLength A Γ) :=
  ⟨measurable_arcMeasure, arcMeasure_univ_eq, fun γ f h1 h2 => arcMeasure_comp_eq γ f h1 h2,
    arcMeasure_const, extremalLength_empty, fun A _ _ h => extremalLength_anti A h⟩

theorem traffic_bound (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) [SigmaFinite A] (Q : Measure (Curve X)) [IsProbabilityMeasure Q]
    (Γ : Set (Curve X)) (σ : X → ℝ≥0∞) (hrect : ∀ᵐ γ : Curve X ∂Q, eVariationOn γ univ < ∞) :
    MeasurableSet Γ → Q Γ = 1 → IsTrafficDensity A Q σ → energy A σ < ∞ →
    extremalLength A Γ ≤ energy A σ ∧
    (∀ B : Set (Curve X), MeasurableSet B → 0 < Q B →
      IsProbabilityMeasure (restrictFlow Q B) ∧
      traffic (restrictFlow Q B) ≤ (Q B)⁻¹ • traffic Q ∧
      extremalLength A (Γ ∩ B) ≤ (Q B)⁻¹ ^ 2 * energy A σ) ∧
    (∀ f : Curve X → Curve X, Measurable f →
      (∀ᵐ γ ∂Q, IsSubcurve (f γ) γ) → traffic (Q.map f) ≤ traffic Q) := by
  intro hΓ hQΓ hσ hE
  have hQ := aemeasurable_arcMeasure Q hrect
  have hae : ∀ᵐ γ ∂Q, γ ∈ Γ := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hΓ).2 hQΓ
  refine ⟨extremalLength_le_of_traffic hσ.1 hQ hae hσ.2.2.le, fun B hB hp => ?_, fun f hf hs => ?_⟩
  · have hpt : Q B ≠ ∞ := measure_ne_top _ _
    have hprob : IsProbabilityMeasure (restrictFlow Q B) := ⟨by
      simp [restrictFlow, ENNReal.inv_mul_cancel hp.ne' hpt]⟩
    have hac : restrictFlow Q B ≪ Q :=
      (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
    have hQB : AEMeasurable arcMeasure (restrictFlow Q B) := hQ.mono_ac hac
    have htr : traffic (restrictFlow Q B) ≤ (Q B)⁻¹ • traffic Q := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [traffic, Measure.bind_apply hs hQB, restrictFlow, lintegral_smul_measure,
        Measure.smul_apply, traffic, Measure.bind_apply hs hQ]
      simp only [smul_eq_mul]
      gcongr
      exact Measure.restrict_le_self
    refine ⟨hprob, htr, ?_⟩
    have h1 : energy A (fun x => (Q B)⁻¹ * σ x) = (Q B)⁻¹ ^ 2 * energy A σ := by
      simp only [energy, mul_pow]; rw [lintegral_const_mul _ (hσ.1.pow_const 2)]
    rw [← h1]
    refine extremalLength_le_of_traffic (hσ.1.const_mul _) hQB ?_ ?_
    · have h2 : ∀ᵐ γ ∂restrictFlow Q B, γ ∈ B :=
        Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hB)
      filter_upwards [hac.ae_le hae, h2] with γ h3 h4 using ⟨h3, h4⟩
    · refine htr.trans (le_of_eq ?_)
      rw [hσ.2.2]; exact (withDensity_smul _ hσ.1).symm
  · have h1 : ∀ᵐ γ : Curve X ∂Q.map f, eVariationOn γ univ < ∞ := by
      refine (ae_map_iff hf.aemeasurable (p := fun γ : Curve X => eVariationOn γ univ < ∞)
        (measurable_variation univ measurableSet_Iio)).2 ?_
      filter_upwards [hrect, hs] with γ h2 h3
      rw [← arcMeasure_univ_eq] at h2 ⊢
      exact (arcMeasure_subcurve h3 univ).trans_lt h2
    have h2 := aemeasurable_arcMeasure _ h1
    refine Measure.le_iff.2 fun s hsm => ?_
    rw [traffic, traffic, Measure.bind_apply hsm h2, Measure.bind_apply hsm hQ]
    refine (lintegral_map' ((Measure.measurable_coe hsm).comp_aemeasurable h2)
      hf.aemeasurable).trans_le ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hs] with γ h3 using arcMeasure_subcurve h3 s

theorem comparison (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : Measure X)
    (Γ Δ : Set (Curve X)) (h : MandatorySubcrossing Γ Δ) :
    extremalLength A Δ ≤ extremalLength A Γ := comparison' A h

end CriticalFK.P30
