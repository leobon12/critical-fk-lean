import CriticalFK.P204Windows

/-! P205: measurability of selected objects from an identity of outer measures. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P205

/-- Caratheodory: a set which splits the total mass is measurable up to a null set. -/
theorem null_of_split {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (h : ν S + ν Sᶜ ≤ ν univ) : NullMeasurableSet S ν := by
  set A := toMeasurable ν S with hA
  set B := toMeasurable ν Sᶜ with hB
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hSA : S ⊆ A := subset_toMeasurable _ _
  have hSB : Sᶜ ⊆ B := subset_toMeasurable _ _
  have hU : A ∪ B = univ := by
    rw [← univ_subset_iff, ← union_compl_self S]
    exact union_subset_union hSA hSB
  have h1 : ν (A ∩ B) = 0 := by
    have h2 := measure_union_add_inter (μ := ν) A hBm
    rw [hU, measure_toMeasurable, measure_toMeasurable] at h2
    have h3 : ν univ + ν (A ∩ B) ≤ ν univ + 0 := by rw [h2, add_zero]; exact h
    exact le_zero_iff.1 ((ENNReal.add_le_add_iff_left (measure_ne_top ν _)).1 h3)
  refine hAm.nullMeasurableSet.congr ?_
  have h4 : A \ S ⊆ A ∩ B := fun x hx => ⟨hx.1, hSB hx.2⟩
  refine (ae_eq_set (s := A) (t := S)).2 ⟨measure_mono_null h4 h1, ?_⟩
  rw [sdiff_eq_empty.2 hSA, measure_empty]

/-- A function of a record is measurable up to a null set as soon as its pullback is. -/
theorem aem_descend {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {μ : Measure X} [SFinite μ] {π : X → Y}
    (hπ : Measurable π) {f : Y → Z} (h : AEMeasurable (fun x => f (π x)) μ) :
    AEMeasurable f (μ.map π) := by
  have h1 : AEMeasurable (fun x => f (π x)) μ.toFinite :=
    h.mono_ac (toFinite_absolutelyContinuous μ)
  have h2 : AEMeasurable f (μ.toFinite.map π) := by
    have := Measure.isFiniteMeasure_map μ.toFinite π
    refine NullMeasurable.aemeasurable fun A hA => null_of_split ?_
    have h3 : NullMeasurableSet (π ⁻¹' (f ⁻¹' A)) μ.toFinite := h1.nullMeasurable hA
    rw [P204.map_apply_of_standardBorel_source μ.toFinite hπ,
      P204.map_apply_of_standardBorel_source μ.toFinite hπ,
      P204.map_apply_of_standardBorel_source μ.toFinite hπ, preimage_compl, preimage_univ,
      measure_add_measure_compl₀ h3]
  exact h2.mono_ac ((absolutelyContinuous_toFinite μ).map hπ)

/-- Windows of the record. -/
theorem aem_of_windows {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X}
    {f : X → Z} {E : ℕ → Set X} (hE : ⋃ n, E n = univ)
    (h : ∀ n, AEMeasurable f (μ.restrict (E n))) : AEMeasurable f μ := by
  have := aemeasurable_iUnion_iff.2 h
  rwa [hE, Measure.restrict_univ] at this

/-- An outer kernel identity on a finite window makes the selected object measurable. -/
theorem aem_of_law {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {μ : Measure X} {E : Set X} (hE : MeasurableSet E)
    (hfin : μ E < ∞) {f : X → Z} (L : X → Measure Z)
    (h : ∀ A, MeasurableSet A → μ {x | x ∈ E ∧ f x ∈ A} = ∫⁻ x in E, L x A ∂μ) :
    AEMeasurable f (μ.restrict E) := by
  have : IsFiniteMeasure (μ.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine NullMeasurable.aemeasurable fun A hA => null_of_split ?_
  have e : ∀ B : Set Z, MeasurableSet B → (μ.restrict E) (f ⁻¹' B) = ∫⁻ x in E, L x B ∂μ := by
    intro B hB
    rw [Measure.restrict_apply' hE, ← h B hB]
    congr 1
    ext x
    exact and_comm
  rw [← preimage_compl, e A hA, e _ hA.compl, ← preimage_univ (f := f), e _ MeasurableSet.univ]
  refine (le_lintegral_add _ _).trans (le_of_eq (lintegral_congr fun x => ?_))
  exact measure_add_measure_compl hA

/-- A property of the first coordinate survives an arbitrary total map. -/
theorem aem_fst_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass (X × Y)] {μ : Measure X} {g : X → Y} {f : X → Z} (h : AEMeasurable f μ) :
    AEMeasurable (fun x : X × Y => f x.1) (μ.map fun x => (x, g x)) := by
  by_cases hg : AEMeasurable (fun x => (x, g x)) μ
  · have h1 : (μ.map fun x => (x, g x)).map Prod.fst = μ := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hg]
      exact Measure.map_id
    exact AEMeasurable.comp_measurable (g := f) (f := Prod.fst) (by rwa [h1]) measurable_fst
  · by_cases hμ : μ = 0
    · rw [hμ, Measure.map_zero]
      exact aemeasurable_zero_measure
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg hμ]
      exact aemeasurable_dirac

end CriticalFK.P205
