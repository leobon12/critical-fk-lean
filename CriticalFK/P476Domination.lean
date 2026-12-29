import CriticalFK.P212Marks
import CriticalFK.P11SampleFacts

/-! A readable law is dominated by the mixture selected by its measurable parameter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace CriticalFK.P476

 theorem readable_domination {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Z → Measure X} (hK : Measurable K) {f : X → Z} (hf : Measurable f)
    {G : Set Z} (hG : MeasurableSet G)
    (hcon : ∀ z ∈ G, ∀ᵐ x ∂K z, f x = z)
    (hread : ∀ R : X → Prop, MeasurableSet {x | R x} → (∀ ρ : Measure Z, IsProbabilityMeasure ρ →
      (∀ᵐ z ∂ρ, z ∈ G) → ∀ᵐ x ∂ρ.bind K, R x) → ∀ᵐ x ∂μ, R x) :
    (∀ᵐ z ∂μ.map f, z ∈ G) ∧ μ ≪ (μ.map f).bind K := by
  have hpos : ∀ᵐ x ∂μ, f x ∈ G := by
    apply hread _ (hf hG)
    intro ρ _ hρ
    apply P11.ae_bind_of_measurable hK.aemeasurable (hf hG)
    exact hρ.mono fun z hz => (hcon z hz).mono fun x hx => hx ▸ hz
  refine ⟨(ae_map_iff hf.aemeasurable hG).2 hpos, Measure.AbsolutelyContinuous.mk ?_⟩
  intro B hB hB0
  let C : Set Z := {z | K z B = 0}
  have hC : MeasurableSet C := ((Measure.measurable_coe hB).comp hK) (measurableSet_singleton 0)
  have hzero : ∀ᵐ z ∂μ.map f, z ∈ C := by
    rw [Measure.bind_apply hB hK.aemeasurable] at hB0
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hB).comp hK)).1 hB0
  have hc : ∀ᵐ x ∂μ, f x ∈ C := ae_of_ae_map hf.aemeasurable hzero
  have hr : ∀ᵐ x ∂μ, ¬ (x ∈ B ∧ f x ∈ C) := by
    apply hread _ (hB.inter (hf hC)).compl
    intro ρ _ hρ
    apply P11.ae_bind_of_measurable hK.aemeasurable (hB.inter (hf hC)).compl
    filter_upwards [hρ] with z hz
    by_cases hzC : z ∈ C
    · exact (measure_eq_zero_iff_ae_notMem.1 hzC).mono fun x hx h => hx h.1
    · exact (hcon z hz).mono fun x hx h => hzC (hx ▸ h.2)
  exact measure_eq_zero_iff_ae_notMem.2 (hr.and hc |>.mono fun x hx h => hx.1 ⟨h,hx.2⟩)

end CriticalFK.P476
