import Mathlib

/-! # P456. Two weights which agree on boxes -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P456

variable {Ω X ι Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

lemma ind_box (P : Finset ι) (t : ι → Set Y) (x : ι → Y) : ((P : Set ι).pi t).indicator (1 : (ι → Y) → ℝ≥0∞) x = ∏ σ ∈ P, (t σ).indicator (1 : Y → ℝ≥0∞) (x σ) := by
  classical
  by_cases h : x ∈ (P : Set ι).pi t
  · rw [indicator_of_mem h, Finset.prod_eq_one fun σ hσ => indicator_of_mem (h σ hσ) _]; rfl
  · rw [indicator_of_notMem h]
    have : ∃ σ ∈ P, x σ ∉ t σ := by
      by_contra hc
      push Not at hc
      exact h fun σ hσ => hc σ hσ
    obtain ⟨σ, hσ, hx⟩ := this
    exact (Finset.prod_eq_zero hσ (indicator_of_notMem hx _)).symm

/-- Finite measures on a product with a countable product agree if they agree on boxes. -/
lemma ext_box [Countable ι] {μ ν : Measure (X × (ι → Y))} [IsFiniteMeasure μ]
    (H : ∀ (A : Set X) (P : Finset ι) (t : ι → Set Y), MeasurableSet A → (∀ σ, MeasurableSet (t σ)) → μ (A ×ˢ (P : Set ι).pi t) = ν (A ×ˢ (P : Set ι).pi t)) : μ = ν := by
  have huniv : univ = ((∅ : Finset ι) : Set ι).pi fun _ => (univ : Set Y) := by simp
  refine Measure.ext_prod fun {A C} hA hC => ?_
  let μ' : Measure (ι → Y) := (μ.restrict (A ×ˢ univ)).map Prod.snd
  let ν' : Measure (ι → Y) := (ν.restrict (A ×ˢ univ)).map Prod.snd
  have e : ∀ (m : Measure (X × (ι → Y))) {C : Set (ι → Y)}, MeasurableSet C → (m.restrict (A ×ˢ univ)).map Prod.snd C = m (A ×ˢ C) := by
    intro m C hC
    rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (measurable_snd hC)]
    congr 1
    ext p; simp [and_comm]
  have fin : IsFiniteMeasure μ' := by unfold μ'; infer_instance
  have hbox : ∀ (P : Finset ι) (t : ι → Set Y), (∀ σ, MeasurableSet (t σ)) → μ' ((P : Set ι).pi t) = ν' ((P : Set ι).pi t) := fun P t ht => by
    have hm : MeasurableSet ((P : Set ι).pi t) := MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht i
    exact (e μ hm).trans ((H A P t hA ht).trans (e ν hm).symm)
  have key : μ' = ν' := by
    refine ext_of_generate_finite (squareCylinders fun _ : ι => {s : Set Y | MeasurableSet s}) generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ) ?_ ?_
    · rintro s ⟨P, t, ht, rfl⟩
      exact hbox P t fun σ => ht σ (mem_univ σ)
    · rw [huniv]; exact hbox ∅ _ fun _ => .univ
  exact (e μ hC).symm.trans ((congrArg (fun m : Measure (ι → Y) => m C) key).trans (e ν hC))

/-- **Two weights which agree on boxes agree.** -/
theorem box_ext [Countable ι] {β : Measure Ω} {W1 W2 : Ω → ℝ≥0∞} (h1 : Measurable W1) (h2 : Measurable W2) (hfin : ∫⁻ e, W1 e ∂β ≠ ⊤)
    {D1 : Ω → X} {D2 : Ω → ι → Y} (hD1 : Measurable D1) (hD2 : Measurable D2)
    (H : ∀ (A : Set X) (P : Finset ι) (t : ι → Set Y), MeasurableSet A → (∀ σ, MeasurableSet (t σ)) →
      ∫⁻ e, W1 e * (A.indicator (1 : X → ℝ≥0∞) (D1 e) * ∏ σ ∈ P, (t σ).indicator (1 : Y → ℝ≥0∞) (D2 e σ)) ∂β =
        ∫⁻ e, W2 e * (A.indicator (1 : X → ℝ≥0∞) (D1 e) * ∏ σ ∈ P, (t σ).indicator (1 : Y → ℝ≥0∞) (D2 e σ)) ∂β)
    {G : X × (ι → Y) → ℝ≥0∞} (hG : Measurable G) : ∫⁻ e, W1 e * G (D1 e, D2 e) ∂β = ∫⁻ e, W2 e * G (D1 e, D2 e) ∂β := by
  have hD : Measurable fun e => (D1 e, D2 e) := hD1.prodMk hD2
  have back : ∀ {W : Ω → ℝ≥0∞}, Measurable W → ∀ {G : X × (ι → Y) → ℝ≥0∞}, Measurable G →
      ∫⁻ q, G q ∂(β.withDensity W).map (fun e => (D1 e, D2 e)) = ∫⁻ e, W e * G (D1 e, D2 e) ∂β := fun hW G hG => by
    rw [lintegral_map hG hD]
    exact lintegral_withDensity_eq_lintegral_mul _ hW (hG.comp hD)
  have fin : IsFiniteMeasure (β.withDensity W1) := isFiniteMeasure_withDensity hfin
  have key : (β.withDensity W1).map (fun e => (D1 e, D2 e)) = (β.withDensity W2).map (fun e => (D1 e, D2 e)) := by
    refine ext_box fun A P t hA ht => ?_
    have hm : MeasurableSet (A ×ˢ (P : Set ι).pi t) := hA.prod (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht i)
    have e1 : ∀ e, (A ×ˢ (P : Set ι).pi t).indicator (1 : X × (ι → Y) → ℝ≥0∞) (D1 e, D2 e) =
        A.indicator (1 : X → ℝ≥0∞) (D1 e) * ∏ σ ∈ P, (t σ).indicator (1 : Y → ℝ≥0∞) (D2 e σ) := fun e => by
      rw [← ind_box, ← indicator_prod_one]
    rw [← lintegral_indicator_one hm, ← lintegral_indicator_one hm, back h1 (measurable_one.indicator hm), back h2 (measurable_one.indicator hm)]
    simp only [e1]
    exact H A P t hA ht
  rw [← back h1 hG, key, back h2 hG]

end CriticalFK.P456
