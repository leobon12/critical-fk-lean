import CriticalFK.P30Flow
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! P335: obtaining a genuine traffic measure from averaged arclength identities. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15

theorem lintegral_lt_top_of_energy {X : Type*} [MeasurableSpace X]
    {A : Measure X} {σ : X → ℝ≥0∞} (hσ : Measurable σ)
    {T : Set X} (hT : MeasurableSet T) (hv : A T < ∞)
    (hs : ∀ x ∉ T, σ x = 0) (he : energy A σ < ∞) :
    ∫⁻ x, σ x ∂A < ∞ := by
  have h := P30.cauchy_schwarz A (measurable_const.indicator hT) hσ
    (ρ := T.indicator fun _ => 1)
  have hmul : (fun x => T.indicator (fun _ => (1 : ℝ≥0∞)) x * σ x) = σ := by
    funext x
    by_cases hx : x ∈ T <;> simp [hx, hs]
  have hi : energy A (T.indicator fun _ => 1) = A T := by
    unfold energy
    have hp : (fun x => (T.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ 2) =
        T.indicator (fun _ => 1) := by
      funext x; by_cases hx : x ∈ T <;> simp [hx]
    rw [hp, lintegral_indicator hT, lintegral_one, Measure.restrict_apply_univ]
  rw [hmul, hi] at h
  have hp := h.trans_lt (ENNReal.mul_lt_top hv he)
  by_contra hn
  have ht : ∫⁻ x, σ x ∂A = ∞ := not_lt_top_iff.1 hn
  simp [ht] at hp

/-- The integral identity implies rectifiability almost surely, before `bind` is used. -/
theorem trafficDensity_of_averages {X Ω : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (η : Ω → Curve X) (hη : Measurable η)
    (A : Measure X) (σ : X → ℝ≥0∞) (hσ : Measurable σ)
    (hi : ∫⁻ x, σ x ∂A < ∞)
    (hav : ∀ F : X → ℝ≥0∞, Measurable F →
      (∫⁻ s, lineIntegral F (η s) ∂μ) = ∫⁻ x, F x * σ x ∂A) :
    IsTrafficDensity A (μ.map η) σ := by
  have hlen : (∫⁻ s, eVariationOn (η s) univ ∂μ) < ∞ := by
    have h := hav (fun _ => 1) measurable_const
    simp only [lineIntegral, lintegral_one, P30.arcMeasure_univ_eq, one_mul] at h
    rwa [h]
  have har : ∀ᵐ (γ : Curve X) ∂μ.map η, eVariationOn γ univ < ∞ := by
    apply (ae_map_iff hη.aemeasurable (p := fun γ : Curve X =>
      eVariationOn γ univ < ∞) (P30.measurable_variation univ measurableSet_Iio)).2
    exact ae_lt_top ((P30.measurable_variation univ).comp hη) hlen.ne
  have hm := P30.aemeasurable_arcMeasure (μ.map η) har
  refine ⟨hσ, har, ?_⟩
  apply Measure.ext
  intro B hB
  have hmb : AEMeasurable (fun γ : Curve X => arcMeasure γ B) (μ.map η) :=
    (Measure.measurable_coe hB).comp_aemeasurable hm
  rw [traffic, Measure.bind_apply hB hm,
    lintegral_map' hmb hη.aemeasurable,
    withDensity_apply _ hB]
  have h := hav (B.indicator fun _ => 1) (measurable_const.indicator hB)
  have hleft : ∀ s, lineIntegral (B.indicator fun _ => 1) (η s) = arcMeasure (η s) B := by
    intro s
    rw [lineIntegral, lintegral_indicator hB, lintegral_one, Measure.restrict_apply_univ]
  simp only [hleft] at h
  rw [h, ← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B <;> simp [hx]

end CriticalFK.P335
