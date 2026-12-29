import CriticalFK.P626Plan
import CriticalFK.P606Within
import MoT.S15O3A

/-! P724, part 4: outer measure of an arbitrary set under image laws, and sets of (field, loops) which do not
notice continuous additions to the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3

/-- **The image law and the outer measure**: equality for every set, measurable or not. -/
theorem outer_map {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace E]
    [StandardBorelSpace E] {μ : Measure Ω} [SFinite μ] {f : Ω → E} (hf : AEMeasurable f μ) (A : Set E) :
    μ.map f A = μ (f ⁻¹' A) := by
  refine le_antisymm ?_ (Measure.le_map_apply hf A)
  set B := toMeasurable μ (f ⁻¹' A) with hB
  have mB : MeasurableSet B := measurableSet_toMeasurable _ _
  have h1 : ∀ᵐ x ∂(μ.restrict Bᶜ).map f, x ∉ A := by
    refine S15O3.ae_map_law hf.restrict ((ae_restrict_iff' mB.compl).2 (Eventually.of_forall fun ω hω hA => hω ?_))
    exact subset_toMeasurable _ _ hA
  have h2 : (μ.restrict Bᶜ).map f A = 0 := by simpa [ae_iff] using h1
  have h3 : μ.map f = (μ.restrict B).map f + (μ.restrict Bᶜ).map f := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) mB]
    exact AEMeasurable.map_add₀ hf.restrict hf.restrict
  calc μ.map f A = (μ.restrict B).map f A := by rw [h3, Measure.add_apply, h2, add_zero]
    _ ≤ (μ.restrict B).map f univ := measure_mono (subset_univ _)
    _ = μ B := by rw [Measure.map_apply_of_aemeasurable hf.restrict MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    _ = μ (f ⁻¹' A) := measure_toMeasurable _

instance polishColl : PolishSpace LoopCollection := collection_polish
instance nonemptyColl : Nonempty LoopCollection := nonempty_of_isProbabilityMeasure (nestP : Measure LoopCollection)

theorem aem_left {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
    {ν : Measure Z} [SFinite μ] [SFinite ν] {f : X → Y} (hf : AEMeasurable f μ) :
    AEMeasurable (Prod.map f (id : Z → Z)) (μ.prod ν) :=
  (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable

theorem map_left {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
    {ν : Measure Z} [SFinite μ] [SFinite ν] {f : X → Y} (hf : AEMeasurable f μ) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
  have he : Prod.map f (id : Z → Z) =ᵐ[μ.prod ν] Prod.map (hf.mk f) id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.ae_eq_mk] with p hp
    exact Prod.ext hp rfl
  rw [Measure.map_congr he, ← Measure.map_prod_map _ _ hf.measurable_mk measurable_id, Measure.map_id,
    Measure.map_congr hf.ae_eq_mk]

/-- The same for one factor of a product. -/
theorem outer_left {Ω E Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {μ : Measure Ω} [SFinite μ]
    {ρ : Measure Z} [SFinite ρ] {f : Ω → E} (hf : AEMeasurable f μ) (A : Set (E × Z)) :
    (μ.map f).prod ρ A = (μ.prod ρ) {x | (f x.1, x.2) ∈ A} := by
  rw [map_left hf, outer_map (aem_left hf)]; rfl

/-- A set of pairs (field, loops) which does not notice continuous additions. -/
def Stable {W : Window} (E : Set (Fld W × LoopCollection)) : Prop :=
  ∀ (h : Fld W) (Γ : LoopCollection) (w : ℂ → ℝ), ContinuousOn w (points W) → ((h + regular W w, Γ) ∈ E ↔ (h, Γ) ∈ E)

theorem Stable.eq {W : Window} {E : Set (Fld W × LoopCollection)} (hE : Stable E) {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [SFinite P] {ρ : Measure LoopCollection} [SFinite ρ]
    {X X' : Ω → Fld W} (hX : AEMeasurable X P) (hX' : AEMeasurable X' P)
    (h : ∀ᵐ ω ∂P, ∃ w, ContinuousOn w (points W) ∧ X' ω = X ω + regular W w) :
    (P.map X).prod ρ E = (P.map X').prod ρ E := by
  rw [outer_left hX, outer_left hX']
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with x hx
  obtain ⟨w, hw, e⟩ := hx
  exact propext (by show (X x.1, x.2) ∈ E ↔ (X' x.1, x.2) ∈ E; rw [e]; exact (hE _ _ w hw).symm)

end CriticalFK.P724
