import CriticalFK.S33StatementsEnds
import CriticalFK.P46ChartReads
import CriticalFK.P11AreaShift

/-! Measurability and the elementary sampling clauses for the two-end law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P65
open ST2 S33

theorem measurable_endMarks : Measurable endMarks := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp only [endMarks, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · exact measurable_const
  · exact measurable_id
  · exact measurable_const

theorem measurable_endPair (h : PlaneField) :
    Measurable (fun x : Sphere => (h, endMarks x)) :=
  measurable_const.prodMk measurable_endMarks

theorem end_kernel_measurable (γ : ℝ) :
    Measurable (fun h : PlaneField => (originalArea γ h).map fun x => (h, endMarks x)) := by
  let κ := (P11.sphereAreaKernel γ).map endMarks
  have hm := ((Kernel.deterministic (id : PlaneField → PlaneField) measurable_id) ×ₖ κ).measurable
  convert hm using 1
  funext h
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
    Kernel.map_apply _ measurable_endMarks, Measure.map_map measurable_prodMk_left measurable_endMarks]
  simp only [P11.sphereAreaKernel, Kernel.map_apply _ P11.measurable_pt]
  rfl

theorem end_probability {γ : ℝ} (h : SubcriticalSetup γ) :
    IsProbabilityMeasure (endSamples γ) := by
  haveI := h.raw_probability
  apply isProbabilityMeasure_bind (end_kernel_measurable γ).aemeasurable
  filter_upwards [h.raw_area_one] with f hf
  haveI : IsProbabilityMeasure (originalArea γ f) := ⟨hf⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_endPair f).aemeasurable).2
    inferInstance

theorem end_distinct {γ : ℝ} (h : SubcriticalSetup γ) :
    ∀ᵐ s ∂endSamples γ, DistinctMarks s.2 := by
  apply P11.ae_bind_of_measurable (end_kernel_measurable γ).aemeasurable
    (measurable_snd P11.measurableSet_distinct)
  filter_upwards [h.raw_no_atoms, h.raw_area_one] with f hf ha
  have : IsProbabilityMeasure (originalArea γ f) := ⟨ha⟩
  apply MoT.S15O3.ae_map_law (measurable_endPair f).aemeasurable
  have h0 : ∀ᵐ x ∂originalArea γ f, x ≠ pt 0 := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using hf (pt 0)
  have hi : ∀ᵐ x ∂originalArea γ f, x ≠ pole := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using hf pole
  filter_upwards [h0, hi] with x hx hi
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [endMarks, pt, pole]

theorem measurable_normalizing_recoordinate (γ : ℝ) :
    Measurable (fun x : HMinusOne × (Fin 3 → Sphere) =>
      recoordinate (QGamma γ) x.1 (normalizingMap x.2)) := by
  have hm := (P46.measurable_coefficient_recoordinate γ).comp
    (measurable_fst.prodMk (P46.measurable_tripleCoefficients.comp measurable_snd))
  convert hm using 1
  funext x
  change recoordinate (QGamma γ) x.1 (normalizingMap x.2) =
    recoordinate (QGamma γ) x.1 (P46.coefficientMap (P46.tripleCoefficients x.2))
  rw [P46.coefficientMap_triple_all]

theorem measurable_hGamma (γ : ℝ) : Measurable (hGamma γ) :=
  (P11.measurable_localField _).comp ((measurable_normalizing_recoordinate γ).comp
    (((P11.measurable_scalarize _).comp measurable_fst).prodMk measurable_snd))

theorem measurable_shiftedField (γ : ℝ) : Measurable (shiftedField γ) :=
  MoT.S04C3.meas_shift (measurable_hGamma γ) measurable_const

theorem measurable_originalArea (γ : ℝ) : Measurable (originalArea γ) :=
  (Measure.measurable_map pt P11.measurable_pt).comp (MoT.S04C3.meas_plane γ)

theorem measurable_nuGamma (γ : ℝ) : Measurable (nuGamma γ) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  exact (((Measure.measurable_coe hE).comp (measurable_originalArea γ)).comp
    (measurable_shiftedField γ)).const_mul _

theorem measurable_subcriticalState (γ : ℝ) : Measurable (subcriticalState γ) :=
  P46.measurable_state_pair
    ((P11.measurable_scalarize _).comp (measurable_shiftedField γ))
    (measurable_nuGamma γ)

theorem end_sampling_clauses_of (h : ST2.SubcriticalSetupAll) :
    ∀ γ : ℝ, Subcritical γ →
      Measurable (fun f : PlaneField => (originalArea γ f).map fun x => (f, endMarks x)) ∧
      IsProbabilityMeasure (endSamples γ) ∧
      (∀ᵐ s ∂endSamples γ, DistinctMarks s.2) ∧
      AEMeasurable (subcriticalState γ) (endSamples γ) := by
  intro γ hγ
  exact ⟨end_kernel_measurable γ, end_probability (h γ hγ), end_distinct (h γ hγ),
    (measurable_subcriticalState γ).aemeasurable⟩

end CriticalFK.P65
