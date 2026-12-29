import CriticalFK.P101Select

/-! The image of a measure under a Borel map of standard Borel spaces, on ALL sets (the projection theorem).
So a statement on the image space may be read on the source, without a measurable section. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P100

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [SFinite μ] {φ : X → Y}

theorem null_image (hφ : Measurable φ) {ν : Measure Y} [SFinite ν] {S : Set X} (hS : MeasurableSet S) :
    NullMeasurableSet (φ '' S) ν := by
  have he := measurableEmbedding_embeddingReal X
  have hE : MeasurableSet ((fun x => (φ x, embeddingReal X x)) '' S) :=
    hS.image_of_measurable_injOn (hφ.prodMk he.measurable) fun a _ b _ h => he.injective (Prod.ext_iff.1 h).2
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj ν hE
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨embeddingReal X x, x, hx, rfl⟩
  · rintro ⟨r, x, hx, e⟩
    exact ⟨x, hx, (Prod.ext_iff.1 e).1⟩

/-- **The image measure of every set.** -/
theorem map_any (hφ : Measurable φ) (I : Set Y) : μ.map φ I = μ (φ ⁻¹' I) := by
  refine le_antisymm ?_ (Measure.le_map_apply hφ.aemeasurable I)
  set H := toMeasurable μ (φ ⁻¹' I) with hH
  have mH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hN := null_image (ν := μ.map φ) hφ mH.compl
  have h1 : I ⊆ (φ '' Hᶜ)ᶜ := fun y hy => by
    rintro ⟨x, hx, rfl⟩
    exact hx (subset_toMeasurable _ _ hy)
  calc μ.map φ I ≤ μ.map φ (φ '' Hᶜ)ᶜ := measure_mono h1
    _ = μ (φ ⁻¹' (φ '' Hᶜ)ᶜ) := Measure.map_apply₀ hφ.aemeasurable hN.compl
    _ ≤ μ H := measure_mono fun x hx => by_contra fun k => hx ⟨x, k, rfl⟩
    _ = μ (φ ⁻¹' I) := measure_toMeasurable _

theorem ae_map_any (hφ : Measurable φ) {p : Y → Prop} : (∀ᵐ y ∂μ.map φ, p y) ↔ ∀ᵐ x ∂μ, p (φ x) := by
  rw [ae_iff, ae_iff, map_any hφ]; rfl

/-- Measurability up to null sets comes down to the image. -/
theorem null_down (hφ : Measurable φ) {I : Set Y} (h : NullMeasurableSet (φ ⁻¹' I) μ) : NullMeasurableSet I (μ.map φ) := by
  obtain ⟨S, hS1, mS, hS2⟩ := h.exists_measurable_subset_ae_eq
  obtain ⟨T, hT1, mT, hT2⟩ := h.compl.exists_measurable_subset_ae_eq
  have hn : μ (S ∪ T)ᶜ = 0 := by
    have a := ae_eq_set.1 hS2.symm
    have b := ae_eq_set.1 hT2.symm
    refine measure_mono_null (t := (φ ⁻¹' I \ S) ∪ ((φ ⁻¹' I)ᶜ \ T)) (fun x hx => ?_) (measure_union_null a.1 b.1)
    by_cases h : x ∈ φ ⁻¹' I
    · exact Or.inl ⟨h, fun k => hx (Or.inl k)⟩
    · exact Or.inr ⟨h, fun k => hx (Or.inr k)⟩
  have h1 := null_image (ν := μ.map φ) hφ mS
  refine h1.congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [diff_eq_empty.2, measure_empty]; rintro _ ⟨x, hx, rfl⟩; exact hS1 hx
  · rw [map_any hφ]
    refine measure_mono_null (fun x hx => ?_) hn
    rintro (h | h)
    · exact hx.2 ⟨x, h, rfl⟩
    · exact hT1 h hx.1

theorem aemeasurable_down (hφ : Measurable φ) {f : Y → ℝ≥0∞} (h : AEMeasurable (f ∘ φ) μ) : AEMeasurable f (μ.map φ) :=
  NullMeasurable.aemeasurable fun s hs => null_down hφ (h.nullMeasurable hs)

theorem aemeasurable_iff_down (hφ : Measurable φ) {f : Y → ℝ≥0∞} : AEMeasurable f (μ.map φ) ↔ AEMeasurable (f ∘ φ) μ :=
  ⟨fun h => h.comp_measurable hφ, aemeasurable_down hφ⟩

end CriticalFK.P100
#print axioms CriticalFK.P100.aemeasurable_iff_down
