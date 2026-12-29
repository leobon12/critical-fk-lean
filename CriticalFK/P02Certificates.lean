import CriticalFK.P02EventTransfer
import CriticalFK.P02Restriction

/-! Measurable, height-invariant certificates for reference geometry.  The
geometric predicate itself need not be Borel. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- A conull geometric property has a Borel sufficient test, invariant under
all additive constants. The test is chosen using only the reference law. -/
theorem exists_invariant_certificate {U : Window} (ρ : Test U)
    (hρ : (∫ z : ℂ, ρ z) = 1)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (h : Ω → Fld U) (hh : Measurable h)
    (E : Fld U → Prop) (hinv : ∀ η c, E (shift η c) ↔ E η)
    (he : ∀ᵐ ω ∂P, E (h ω)) :
    ∃ C : Set (Fld U), MeasurableSet C ∧
      (∀ η c, shift η c ∈ C ↔ η ∈ C) ∧
      (∀ η ∈ C, E η) ∧ ∀ᵐ ω ∂P, h ω ∈ C := by
  let f : Ω → Fld U := centered ρ ∘ h
  have hf : Measurable f := (measurable_centered ρ).comp hh
  have hec : ∀ᵐ ω ∂P, E (f ω) := he.mono fun ω hω =>
    (hinv (h ω) (-(h ω) ρ)).2 hω
  have hemap := AlmostSureLFPP.Fat0.ae_map_of_ae P hf.aemeasurable hec
  let B := toMeasurable (P.map f) {η | ¬ E η}
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : (P.map f) B = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hemap
  refine ⟨(centered ρ) ⁻¹' Bᶜ, hBm.compl.preimage (measurable_centered ρ),
    fun η c => by simp only [mem_preimage, centered_shift ρ hρ], ?_, ?_⟩
  · intro η hη
    have hc : E (centered ρ η) := by
      by_contra hne
      exact hη (subset_toMeasurable (P.map f) _ hne)
    exact (hinv η (-η ρ)).1 hc
  · have hb : ∀ᵐ η ∂P.map f, η ∈ Bᶜ := by
      simpa only [ae_iff, mem_compl_iff, not_not, setOf_mem_eq] using hB0
    exact ae_of_ae_map hf.aemeasurable hb

end CriticalFK.P02
