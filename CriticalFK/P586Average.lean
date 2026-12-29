import CriticalFK.S21DefsAddress
import CriticalFK.P395Lift
import Mathlib.MeasureTheory.Integral.Average

/-! Two first-moment selections, with measurable envelopes for grid failures. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal
namespace CriticalFK.P586

theorem section_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (X × Y)) (hE : MeasurableSet E) (S : Set Y) (hS : ν Sᶜ = 0) :
    ∃ y ∈ S, μ {x | (x,y) ∈ E} ≤ (μ.prod ν) E := by
  obtain ⟨y,hy,h⟩ := exists_notMem_null_le_lintegral
    (measurable_measure_prodMk_right (μ := μ) hE).aemeasurable hS
  exact ⟨y,not_not.mp hy, h.trans_eq (Measure.prod_apply_symm hE).symm⟩

/-- Countability allows arbitrary samplewise choices. A measurable envelope of
each grid failure has the same measure, so no joint measurability is assumed. -/
theorem select_grid {X Y : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G : Set X) (bad : X → Set Y) (S : Set Y) (hS : ν Sᶜ = 0)
    (hG : μ Gᶜ ≤ 1/4) (hbad : ∀ x, ν (bad x) ≤ 1/4) :
    ∃ y ∈ S, (1/2 : ℝ≥0∞) ≤ μ {x | x ∈ G ∧ y ∉ bad x} := by
  let E : Set (X × Y) := ⋃ x, {x} ×ˢ toMeasurable ν (bad x)
  have hE : MeasurableSet E := MeasurableSet.iUnion fun x =>
    (measurableSet_singleton x).prod (measurableSet_toMeasurable _ _)
  have hsection x : Prod.mk x ⁻¹' E = toMeasurable ν (bad x) := by
    ext y
    simp [E]
  have hmass : (μ.prod ν) E ≤ 1/4 := by
    rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ _ : X, (1/4 : ℝ≥0∞) ∂μ := lintegral_mono fun x => by
        rw [hsection, measure_toMeasurable]
        exact hbad x
      _ = _ := by simp
  obtain ⟨y,hy,hym⟩ := section_le μ ν E hE S hS
  have hsub : {x | y ∈ bad x} ⊆ {x | (x,y) ∈ E} := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_prod.mpr ⟨rfl, subset_toMeasurable ν _ hx⟩⟩
  have hc : μ {x | x ∈ G ∧ y ∉ bad x}ᶜ ≤ 1/2 := by
    calc
      _ = μ (Gᶜ ∪ {x | y ∈ bad x}) := by
        congr 1; ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_union]; tauto
      _ ≤ μ Gᶜ + μ {x | y ∈ bad x} := measure_union_le _ _
      _ ≤ 1/4 + 1/4 := add_le_add hG ((measure_mono hsub).trans (hym.trans hmass))
      _ = _ := by
        have h := congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞))
          (show (1/4 : ℝ≥0) + 1/4 = 1/2 by norm_num)
        simpa using h
  refine ⟨y,hy,?_⟩
  have heq := measure_compl (μ := μ) (s := {x | x ∈ G ∧ y ∉ bad x}ᶜ)
    (Set.to_countable _).measurableSet (measure_ne_top _ _)
  simp only [compl_compl, measure_univ] at heq
  rw [heq]
  calc (1/2 : ℝ≥0∞) = 1 - 1/2 := by norm_num
    _ ≤ _ := tsub_le_tsub_left hc 1

theorem grid_probability {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (S21.gridTranslation T) := by
  refine ⟨?_⟩
  simp only [S21.gridTranslation, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hT)) ENNReal.ofReal_ne_top

theorem grid_support (T : ℝ) : S21.gridTranslation T (Ico 0 T)ᶜ = 0 := by
  simp [S21.gridTranslation, Measure.restrict_apply measurableSet_Ico.compl]

theorem phase_support (K : ℕ) : S20.uniformOn (Finset.range K) {φ | φ < K}ᶜ = 0 := by
  simp [S20.uniformOn, Measure.finsetSum_apply, Finset.sum_eq_zero,
    Finset.mem_range, Measure.dirac_apply']

end CriticalFK.P586
