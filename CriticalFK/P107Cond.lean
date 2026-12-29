import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! P107: the part of an event which is seen by a reading `π`. If the event `S` is decided by
`π` at the points of a set `H` (which need not be measurable), then there is a measurable set of
readings inside `S` which covers `H ∩ S`, up to null sets. No measurable selection is needed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P107

variable {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Z] [StandardBorelSpace Z]

theorem past_interior_finite (ν : Measure Ω) [IsFiniteMeasure ν] {π : Ω → Z} (hπ : Measurable π)
    {S H M : Set Ω} (hS : MeasurableSet S) (hM : ∀ᵐ l ∂ν, l ∈ M)
    (hdet : ∀ l ∈ H, l ∈ S → ∀ l' ∈ M, π l' = π l → l' ∈ S) :
    ∃ B : Set Z, MeasurableSet B ∧ (∀ᵐ l ∂ν, π l ∈ B → l ∈ S) ∧
      ∀ᵐ l ∂ν, l ∈ H → l ∈ S → π l ∈ B := by
  obtain ⟨T, hTM, hT, hT0⟩ : ∃ T : Set Ω, T ⊆ M ∧ MeasurableSet T ∧ ν Tᶜ = 0 := by
    obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hM)
    exact ⟨Nᶜ, fun x hx => by_contra fun h => hx (h1 h), h2.compl, by rwa [compl_compl]⟩
  set κ := condDistrib (id : Ω → Ω) π ν with hκ
  have law : (ν.map π) ⊗ₘ κ = ν.map (fun l => (π l, l)) :=
    compProd_map_condDistrib (X := π) (Y := id) hπ.aemeasurable aemeasurable_id
  have mp : Measurable fun l : Ω => (π l, l) := hπ.prodMk measurable_id
  -- a null set of pairs is null in almost every fibre
  have fib : ∀ E : Set (Z × Ω), MeasurableSet E → (∀ᵐ l ∂ν, (π l, l) ∉ E) →
      ∀ᵐ l ∂ν, κ (π l) (Prod.mk (π l) ⁻¹' E) = 0 := by
    intro E hE h
    have h0 : ((ν.map π) ⊗ₘ κ) E = 0 := by
      rw [law, Measure.map_apply mp hE]
      rw [ae_iff] at h
      simp only [not_not] at h
      exact h
    exact ae_of_ae_map hπ.aemeasurable (Measure.ae_ae_of_ae_compProd (p := fun x => x ∉ E)
      (by rw [ae_iff]; simpa using h0) |>.mono fun z hz => by simpa [ae_iff] using hz)
  refine ⟨{z | κ z Sᶜ = 0}, (κ.measurable_coe hS.compl) (measurableSet_singleton 0), ?_, ?_⟩
  · set B : Set Z := {z | κ z Sᶜ = 0}
    have hB : MeasurableSet B := (κ.measurable_coe hS.compl) (measurableSet_singleton 0)
    have h0 : ((ν.map π) ⊗ₘ κ) (B ×ˢ Sᶜ) = 0 := by
      rw [Measure.compProd_apply (hB.prod hS.compl), lintegral_eq_zero_iff
        (Kernel.measurable_kernel_prodMk_left (hB.prod hS.compl))]
      refine Filter.Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ B
      · refine measure_mono_null (fun l hl => ?_) (show κ z Sᶜ = 0 from hz)
        exact hl.2
      · have : Prod.mk z ⁻¹' (B ×ˢ Sᶜ) = ∅ := by ext l; simp [hz]
        simp [this]
    rw [law, Measure.map_apply mp (hB.prod hS.compl)] at h0
    rw [ae_iff]
    refine measure_mono_null (fun l hl => ?_) h0
    simp only [mem_ofPred_eq, Classical.not_imp] at hl
    exact ⟨hl.1, hl.2⟩
  · have mD : MeasurableSet {p : Z × Ω | π p.2 = p.1 ∧ p.2 ∈ T} :=
      (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).inter (measurable_snd hT)
    have hT' : ∀ᵐ l ∂ν, l ∈ T := by rw [ae_iff]; exact hT0
    filter_upwards [fib _ mD.compl (hT'.mono fun l hl => by simpa using hl)] with l hl hH hlS
    refine measure_mono_null (fun l' hl' => ?_) hl
    show ¬(π l' = π l ∧ l' ∈ T)
    exact fun h => hl' (hdet l hH hlS l' (hTM h.2) h.1)

/-- **The part of an event which is seen by `π`.** -/
theorem past_interior (μ : Measure Ω) [SFinite μ] {π : Ω → Z} (hπ : Measurable π)
    {S H M : Set Ω} (hS : MeasurableSet S) (hM : ∀ᵐ l ∂μ, l ∈ M)
    (hdet : ∀ l ∈ H, l ∈ S → ∀ l' ∈ M, π l' = π l → l' ∈ S) :
    ∃ B : Set Z, MeasurableSet B ∧ (∀ᵐ l ∂μ, π l ∈ B → l ∈ S) ∧
      ∀ᵐ l ∂μ, l ∈ H → l ∈ S → π l ∈ B := by
  have h1 : μ ≪ μ.toFinite := absolutelyContinuous_toFinite μ
  have h2 : μ.toFinite ≪ μ := toFinite_absolutelyContinuous μ
  obtain ⟨B, hB, a, b⟩ := past_interior_finite μ.toFinite hπ hS (h2.ae_le hM) hdet
  exact ⟨B, hB, h1.ae_le a, h1.ae_le b⟩

end CriticalFK.P107
#print axioms CriticalFK.P107.past_interior
