import CriticalFK.P534FieldTransport
import CriticalFK.P513Sphere

/-! The imaginary field is added to a spatial extraction: it is drawn from its conditional law given sphere and loops,
independently of all the rest. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical ProbabilityTheory
namespace CriticalFK.P534
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem preliminary_spec (hU : S10.U6_1b) : IsProbabilityMeasure (S10.preliminaryLaw false) ∧
    (∀ᵐ w ∂S10.preliminaryLaw false, S10.Enumerates w.2 (S10.unmarked w.2)) ∧
    Measurable (fun w : S10.WallSample => S10.unmarked w.2) := by
  obtain ⟨hP, -, hv, hm, -⟩ := (hU false).1
  exact ⟨hP, hv.mono fun _ h => h.2, hm⟩

/-- The kernel on Ω: the field given the target. -/
def fieldKernel (x : SpatialData Ω) (ht : Measurable x.target) : Kernel Ω S10.WallSample :=
  fieldCompanionKernel.comap x.target ht

def fieldSpace (x : SpatialData Ω) (ht : Measurable x.target) : Measure (Ω × S10.WallSample) :=
  x.law ⊗ₘ fieldKernel x ht

theorem fieldSpace_fst (hk : FieldCompanionExtension) (x : SpatialData Ω) [IsProbabilityMeasure x.law]
    (ht : Measurable x.target) : (fieldSpace x ht).map Prod.fst = x.law := by
  have : IsMarkovKernel fieldCompanionKernel := hk.1
  have : IsMarkovKernel (fieldKernel x ht) := by unfold fieldKernel; infer_instance
  exact Measure.fst_compProd _ _

/-- The law of target and field. -/
theorem fieldSpace_target (hk : FieldCompanionExtension) (x : SpatialData Ω) [IsProbabilityMeasure x.law]
    (ht : Measurable x.target) (hl : x.law.map x.target =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)) :
    (fieldSpace x ht).map (fun z => (x.target z.1,z.2)) =
      sphereFieldLaw.map (fun z => ((z.1,S10.unmarked z.2.2),z.2)) := by
  have : IsMarkovKernel fieldCompanionKernel := hk.1
  have : IsMarkovKernel (fieldKernel x ht) := by unfold fieldKernel; infer_instance
  have hm : Measurable (fun z : Ω × S10.WallSample => (x.target z.1,z.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  rw [← hk.2, ← hl]
  ext A hA
  rw [Measure.map_apply hm hA, fieldSpace, Measure.compProd_apply (hm hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) ht]
  rfl

theorem field_companion (hk : FieldCompanionExtension) (hU : S10.U6_1b) (x : SpatialData Ω)
    [IsProbabilityMeasure x.law] (ht : Measurable x.target) (hl : x.law.map x.target =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection))
    (hp : Measurable (fieldPast x)) :
    HasFieldCompanion (pullSpatial x (fieldSpace x ht) Prod.fst) := by
  have hM : IsMarkovKernel fieldCompanionKernel := hk.1
  have hM' : IsMarkovKernel (fieldKernel x ht) := by unfold fieldKernel; infer_instance
  obtain ⟨hP, he, hu⟩ := preliminary_spec hU
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have hst : StandardBorelSpace ST3.LoopCollection := inferInstance
  have hj := fieldSpace_target hk x ht hl
  have hm : Measurable (fun z : Ω × S10.WallSample => (x.target z.1,z.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  have hr : Measurable (fun z : ST2.State × S10.WallSample => ((z.1,S10.unmarked z.2.2),z.2)) :=
    (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
  refine ⟨fun z => z.2.1, fun z => z.2.2, measurable_snd.fst, measurable_snd.snd, ?_, ?_, ?_⟩
  · have hq : Measurable (fun z : (ST2.State × ST3.LoopCollection) × S10.WallSample => (z.1.1,z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have h := congrArg (Measure.map fun z : (ST2.State × ST3.LoopCollection) × S10.WallSample => (z.1.1,z.2)) hj
    rw [Measure.map_map hq hm, Measure.map_map hq hr] at h
    refine h.trans ?_
    exact Measure.map_id
  · obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 he)
    have hS : MeasurableSet {z : (ST2.State × ST3.LoopCollection) × S10.WallSample |
        z.1.2 = S10.unmarked z.2.2 ∧ z.2 ∉ N} :=
      (measurableSet_eq_fun measurable_fst.snd (hu.comp measurable_snd)).inter (measurable_snd hNm.compl)
    have h3 : ∀ᵐ z ∂sphereFieldLaw.map (fun z => ((z.1,S10.unmarked z.2.2),z.2)),
        z.1.2 = S10.unmarked z.2.2 ∧ z.2 ∉ N := by
      refine (ae_map_iff hr.aemeasurable hS).2 ?_
      have : ∀ᵐ w ∂S10.preliminaryLaw false, w ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      exact (Measure.quasiMeasurePreserving_snd.ae this).mono fun z hz => ⟨rfl,hz⟩
    rw [← hj] at h3
    filter_upwards [ae_of_ae_map hm.aemeasurable h3] with z hz
    have h4 : S10.Enumerates z.2.2 (S10.unmarked z.2.2) := by
      by_contra h; exact hz.2 (hN h)
    change S10.Enumerates z.2.2 (x.loops z.1)
    have h5 : x.loops z.1 = S10.unmarked z.2.2 := hz.1
    rw [h5]; exact h4
  · change (fieldSpace x ht).map (fun z => (fieldPast x z.1,z.2)) =
      (fieldSpace x ht).bind ((fun ω => (fieldCompanionKernel (x.target ω)).map (fun w => (fieldPast x ω,w))) ∘ Prod.fst)
    rw [bind_pullback x.law (fieldSpace x ht) Prod.fst measurable_fst (fieldSpace_fst hk x ht) _
      (measurable_kernel_pair _ _ _ ht hp)]
    have hmp : Measurable (fun z : Ω × S10.WallSample => (fieldPast x z.1,z.2)) :=
      (hp.comp measurable_fst).prodMk measurable_snd
    ext A hA
    rw [Measure.map_apply hmp hA, fieldSpace, Measure.compProd_apply (hmp hA),
      Measure.bind_apply hA (measurable_kernel_pair _ _ _ ht hp).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [Measure.map_apply measurable_prodMk_left hA]
    rfl

end CriticalFK.P534
#print axioms CriticalFK.P534.field_companion
