import CriticalFK.P1085Transfer
import ThickPoints.HaZero
import IGBlueprint.Lib.N78_MhgLaw

/-! Arbitrary almost-sure properties pass through finite counting readouts.
No measurability of the property or of a selected conformal chart is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1085

theorem ae_of_tv {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0))
    {P : X → Prop} (h : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, P x) : ∀ᵐ x ∂ν, P x := by
  let B : Set X := ⋂ n, toMeasurable (μ n) {x | ¬ P x}
  have hm : MeasurableSet B := MeasurableSet.iInter fun n => measurableSet_toMeasurable _ _
  have hsub : {x | ¬ P x} ⊆ B := fun x hx =>
    mem_iInter.mpr fun n => subset_toMeasurable (μ n) _ hx
  have hn : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, x ∈ Bᶜ := by
    filter_upwards [h] with n hn
    apply ae_iff.mpr
    change μ n {x | ¬ x ∈ Bᶜ} = 0
    simp only [mem_compl_iff, not_not]
    change μ n B = 0
    apply measure_mono_null (iInter_subset _ n)
    rw [measure_toMeasurable]
    exact ae_iff.mp hn
  have hv := ae_iff.mp (ae_mem_of_tv μ ν hlim hm.compl hn)
  apply ae_iff.mpr
  apply measure_mono_null hsub
  simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hv

/-- The finite measure in the second coordinate is coded by its total mass
and a countable generating pi-system. The predicate itself can be arbitrary. -/
theorem ae_map_finite_readout {X Y Z : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y × Measure Z) (hf : Measurable f)
    (hfin : ∀ᵐ x ∂μ, IsFiniteMeasure (f x).2)
    {P : Y × Measure Z → Prop} (hP : ∀ᵐ x ∂μ, P (f x)) :
    ∀ᵐ y ∂μ.map f, P y := by
  obtain ⟨A, hA, hpi, hgen⟩ := Lib.N78_Mhg.exists_pi Z
  let C : Y × Measure Z → Y × (ℝ≥0∞ × (ℕ → ℝ≥0∞)) :=
    fun y => (y.1, y.2 univ, fun n => y.2 (A n))
  have hC : Measurable C := measurable_fst.prodMk
    (((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd).prodMk
      (Measurable.of_eval fun n => (Measure.measurable_coe (hA n)).comp measurable_snd))
  have hinj (y z : Y × Measure Z) (hy : IsFiniteMeasure y.2)
      (hz : IsFiniteMeasure z.2) (he : C y = C z) : y = z := by
    let := hy
    let := hz
    apply Prod.ext
    · exact congrArg (fun c : Y × (ℝ≥0∞ × (ℕ → ℝ≥0∞)) => c.1) he
    apply ext_of_generate_finite (range A) hgen hpi
    · rintro _ ⟨n, rfl⟩
      exact congrArg (fun t => t.2.2 n) he
    · exact congrArg (fun t => t.2.1) he
  let G : Y × (ℝ≥0∞ × (ℕ → ℝ≥0∞)) → Prop :=
    fun c => ∀ y, IsFiniteMeasure y.2 → C y = c → P y
  have hg : ∀ᵐ x ∂μ, G (C (f x)) := by
    filter_upwards [hfin, hP] with x hx hp y hy he
    simpa only [hinj y (f x) hy hx he] using hp
  have hcg := ThickPoints.Ha.ae_map_of_ae (hC.comp hf) hg
  rw [← Measure.map_map hC hf] at hcg
  have hg' := ae_of_ae_map hC.aemeasurable hcg
  have hfm : MeasurableSet {y : Y × Measure Z | IsFiniteMeasure y.2} :=
    measurable_snd FiniteMeasure.measurableSet_isFiniteMeasure
  have hfin' : ∀ᵐ y ∂μ.map f, IsFiniteMeasure y.2 :=
    (ae_map_iff hf.aemeasurable hfm).mpr hfin
  filter_upwards [hg', hfin'] with y hy hf'
  exact hy y hf' rfl

end CriticalFK.P1085
