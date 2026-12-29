import CriticalFK.P1577Sphere
import CriticalFK.P589Charts
import CriticalFK.P49NormalizeMeasurable
import CriticalFK.P49ThreeMarks
import CriticalFK.P46ChartReads
import CriticalFK.P48MobiusAlgebra

/-! The remaining three steps on the independent loops: `S02.CLE4Product`, `S02.CLE4RandomMap`, `ST4.CLESpecification`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CriticalFK.P1577

theorem CLE4Product_of : CriticalFK.S02.CLE4Product := by
  refine ⟨inferInstance, measurable_fst, measurable_snd, ?_, ?_, ?_, fun A hA B hB => S02.decoratedLaw_rectangle A B hA hB⟩
  · exact indepFun_prod measurable_id measurable_id
  · change ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · change ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- A measurable random map which keeps the second law for every value of the first variable keeps the product. -/
theorem skew {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {g : α → β → β} (hg : Measurable fun p : α × β => g p.1 p.2) (h : ∀ a, ν.map (g a) = ν) :
    (μ.prod ν).map (fun p => (p.1,g p.1 p.2)) = μ.prod ν :=
  ((MeasurePreserving.id μ).skew_product hg (ae_of_all _ h)).map_eq

theorem CLE4RandomMap_of (h1 : CriticalFK.S43.WholePlane) (h2 : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.S02.CLE4RandomMap := by
  refine ⟨fun g hg hm => skew hm fun s => invariant h1 h2 (g s) (hg s), ?_⟩
  have hm : Measurable fun p : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ST3.mapCollection (ST2.normalizingMap p.1.2).symm p.2 := by
    have hc : Measurable fun p : Fin 3 → ST2.Sphere => P589.homeoCode (ST2.normalizingMap p).symm := by
      refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.mpr fun z => ?_)
      exact P49.measurable_normalizingMap_inverse.comp (measurable_id.prodMk measurable_const)
    have h := P589.mapCollection_joint_continuous.measurable.comp ((hc.comp
      (measurable_fst.snd : Measurable fun p : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection => p.1.2)).prodMk
      measurable_snd)
    simpa only [Function.comp_def, P589.homeoCode_homeo] using h
  have := P49.stateAndMarks_probability ST2.Pcrit
  exact ⟨(measurable_fst.prodMk hm).aemeasurable, skew hm fun a => invariant h1 h2 _ (P48.isMobius_symm _ (P46.normalizingMap_mobius _))⟩

theorem image_eq (f : ST3.Sphere ≃ₜ ST3.Sphere) : ST4.imageCollection f = ST3.mapCollection f := by
  funext Γ
  have h : ∃ Δ, ST3.IsImageCollection f Γ Δ := (ST3.imageCollection_exists_unique f Γ).exists
  have e : ST4.imageCollection f Γ = h.choose := dite_eq_left h
  rw [e]
  exact (ST3.imageCollection_exists_unique f Γ).unique h.choose_spec (ST3.mapCollection_spec f Γ)

theorem CLESpecification_of (h1 : CriticalFK.S43.WholePlane) (h2 : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.ST4.CLESpecification := by
  obtain ⟨a, b, c, d, e⟩ := CLE4SphereLaw_of h1 h2
  refine ⟨a, b, fun f hf => ?_, d, e⟩
  rw [image_eq f]
  exact ⟨ST3.mapCollection_spec f, (ST3.mapCollection_continuous f).measurable, c f hf⟩

#print axioms CLE4Product_of
#print axioms CLE4RandomMap_of
#print axioms CLESpecification_of
end CriticalFK.P1577
