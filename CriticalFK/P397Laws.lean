import CriticalFK.S20StatementsLaws
import CriticalFK.P384Words
import CriticalFK.F14TotalNormalization
import CriticalFK.P73Proofs
import CriticalFK.P75SpectralIdentification
import CriticalFK.P81DiskLaw
import CriticalFK.P161PeelLaw

/-! Normalization statements of Section 10 (records): the total record
measures are probability measures and the fallbacks of the helper kernels are
not used.
No hypotheses: the disk equation `S03.E3_3` is the theorem `P73.E3_3_of`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P397
open S20

lemma map_probability {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → B} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

instance disk_probability (p : ℕ) : IsProbabilityMeasure (S03.criticalDisk p) :=
  P81.disk_probability (P75.U3_criticalDisk_of P73.E3_3_of) p

/-- The marked masses of (5.1), with all run vectors, have sum one. -/
lemma markedMass_sum : ∑' a : F14.Step, markedMass a = 1 := by
  simp_rw [markedMass, P384.marked_eq]
  exact F14.raw_alphabet_normalized

instance markedContent_probability : IsProbabilityMeasure markedContentLaw := by
  refine ⟨?_⟩
  rw [markedContentLaw, Measure.sum_apply _ MeasurableSet.univ, ← markedMass_sum]
  refine tsum_congr fun a => ?_
  have : IsProbabilityMeasure ((S03.criticalDisk a.child).map
      (fun D => (a, (⟨a.child, D⟩ : DiskPayload)))) :=
    map_probability (measurable_of_countable _).aemeasurable
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- Mixing probability measures over a discrete space gives a probability measure. -/
lemma bind_probability {A B : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] (κ : A → Measure B)
    (hκ : ∀ a, IsProbabilityMeasure (κ a)) : IsProbabilityMeasure (μ.bind κ) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp

instance uniform_probability : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem RawRecordLaws_of : CriticalFK.S20.RawRecordLaws := by
  refine ⟨inferInstance, fun decorate => ?_, fun sizes _ => ?_⟩
  · have h : Measurable decorate := measurable_of_countable _
    exact ⟨h, map_probability h.aemeasurable⟩
  · refine bind_probability _ _ fun p => ?_
    have : IsProbabilityMeasure (((S03.criticalDisk p.1).prod (S03.criticalDisk p.2)).map
      (fun D => (⟨p.1, D.1⟩, ⟨p.2, D.2⟩) : S03.Disk p.1 × S03.Disk p.2 →
        DiskPayload × DiskPayload)) :=
      map_probability (measurable_of_countable _).aemeasurable
    refine bind_probability _ _ fun D => ?_
    exact map_probability
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)).aemeasurable

theorem HelperKernelFacts_of : CriticalFK.S20.HelperKernelFacts := by
  constructor
  · intro h
    have e : unusedFillingKernel h = S19.freshFillingState h.unusedPerimeters :=
      S13.kernelOrZero_apply _ Measurable.of_discrete h
    refine ⟨e, ?_⟩
    rw [e, S19.freshFillingState]
    have : IsProbabilityMeasure (S19.freshFillings h.unusedPerimeters) := by
      unfold S19.freshFillings; infer_instance
    exact map_probability (measurable_of_countable _).aemeasurable
  · intro h
    have e : helperRawKernel h = (S08.rawWordLaw S03.cStar S03.f S03.gTilde
        (F14.segmentBudget h.startingPerimeter)).map List.ofFn :=
      S13.kernelOrZero_apply _ Measurable.of_discrete h
    refine ⟨e, ?_⟩
    rw [e]
    have := P161.rawMove_probability P73.E3_3_of
    have : IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde
        (F14.segmentBudget h.startingPerimeter)) := by
      unfold S08.rawWordLaw; infer_instance
    exact map_probability (measurable_of_countable _).aemeasurable

instance : MeasurableSingletonClass (Option (SeamChunk × SeamChunk)) := ⟨fun _ => trivial⟩

theorem ReferenceNormalization_of : CriticalFK.S20.ReferenceNormalization := by
  intro Raw _ f hb ho hs ht hd
  have h : IsProbabilityMeasure ((((Measure.pi f.block).prod (Measure.pi f.offset)).prod
      (f.seam.prod f.tags)).map
      (fun z => some (assembleRecord f z.1.1 z.1.2 z.2.1 z.2.2) :
        ((Fin 3 → RawBlock Raw) × (Fin 6 → ℤ)) ×
          (Option (SeamChunk × SeamChunk) × RecordTags) → MaskedRecord Raw)) :=
    map_probability (measurable_of_countable _).aemeasurable
  refine ⟨?_⟩
  rw [elementaryReference, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    h.measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact add_tsub_cancel_of_le hd

end CriticalFK.P397
