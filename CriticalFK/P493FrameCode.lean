import CriticalFK.P493CompactTests
import CriticalFK.S48DefsSphere
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Standard Borel codes for the frames over one fixed cap. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal
namespace CriticalFK.P493
open S48 ST3

abbrev HomeoPair := C(Sphere, Sphere) × C(Sphere, Sphere)

def InversePair (p : HomeoPair) : Prop :=
  (∀ z, p.1 (p.2 z) = z) ∧ ∀ z, p.2 (p.1 z) = z

theorem isClosed_inversePair : IsClosed {p | InversePair p} := by
  have h (z : Sphere) : Continuous fun p : HomeoPair => p.1 (p.2 z) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_eval_const z).comp continuous_snd))
  have h' (z : Sphere) : Continuous fun p : HomeoPair => p.2 (p.1 z) :=
    continuous_eval.comp (continuous_snd.prodMk ((continuous_eval_const z).comp continuous_fst))
  simp only [InversePair, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun z => isClosed_eq (h z) continuous_const).inter
    (isClosed_iInter fun z => isClosed_eq (h' z) continuous_const)

def HomeoCode := {p : HomeoPair // InversePair p}

instance : MeasurableSpace HomeoCode := inferInstanceAs (MeasurableSpace {p : HomeoPair // InversePair p})
instance : TopologicalSpace HomeoCode := inferInstanceAs (TopologicalSpace {p : HomeoPair // InversePair p})
instance : BorelSpace HomeoCode := inferInstanceAs (BorelSpace {p : HomeoPair // InversePair p})
instance : SecondCountableTopology HomeoCode :=
  inferInstanceAs (SecondCountableTopology {p : HomeoPair // InversePair p})
instance : StandardBorelSpace HomeoCode := isClosed_inversePair.measurableSet.standardBorel

def HomeoCode.homeo (p : HomeoCode) : Sphere ≃ₜ Sphere where
  toFun := p.1.1
  invFun := p.1.2
  left_inv := p.2.2
  right_inv := p.2.1
  continuous_toFun := p.1.1.continuous
  continuous_invFun := p.1.2.continuous

def homeoCode (h : Sphere ≃ₜ Sphere) : HomeoCode :=
  ⟨(⟨h, h.continuous⟩, ⟨h.symm, h.symm.continuous⟩), h.apply_symm_apply, h.symm_apply_apply⟩

theorem continuous_homeoCode_eval : Continuous fun p : HomeoCode × Sphere => p.1.homeo p.2 :=
  continuous_eval.comp ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)

variable {D : S08.Filling} (F : Frame D)

abbrev RawFrameCode := HomeoCode × (S09.SourceLoop (capSample F.cap) → ParametrizedLoop)

instance : StandardBorelSpace (RawFrameCode F) := by
  letI : StandardBorelSpace (S09.SourceLoop (capSample F.cap) → ParametrizedLoop) :=
    @StandardBorelSpace.pi_countable (S09.SourceLoop (capSample F.cap)) inferInstance
      (fun _ => ParametrizedLoop) (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod

def changedTour (p : RawFrameCode F) (i : S09.SourceLoop (capSample F.cap)) : ParametrizedLoop :=
  p.1.1.1.comp (F.tour i)

theorem continuous_changedTour (i : S09.SourceLoop (capSample F.cap)) :
    Continuous fun p : RawFrameCode F => changedTour F p i := by
  exact (ContinuousMap.continuous_precomp (F.tour i)).comp
    (continuous_subtype_val.fst.comp continuous_fst)

def ValidFrameCode (p : RawFrameCode F) : Prop :=
  (∀ i, Function.Injective (p.2 i) ∧ compactRange (p.2 i) = compactRange (changedTour F p i)) ∧
  compactRange (p.2 (capLoop F.cap)) = compactRange (F.tour (capLoop F.cap)) ∧
  p.1.homeo OnePoint.infty = OnePoint.infty

theorem measurableSet_validFrameCode : MeasurableSet {p | ValidFrameCode F p} := by
  have ht (i : S09.SourceLoop (capSample F.cap)) : Continuous fun p : RawFrameCode F => p.2 i :=
    (continuous_apply i).comp continuous_snd
  have hi (i : S09.SourceLoop (capSample F.cap)) : MeasurableSet {p : RawFrameCode F |
      Function.Injective (p.2 i) ∧ compactRange (p.2 i) = compactRange (changedTour F p i)} := by
    exact ((IGBlueprint.Lib.N4_6CompactInverse.measurableSet_injective
      (X := LoopCircle) (Y := Sphere)).preimage (ht i).measurable).inter
      (isClosed_eq (continuous_compactRange.comp (ht i))
        (continuous_compactRange.comp (continuous_changedTour F i))).measurableSet
  have hs : MeasurableSet {p : RawFrameCode F |
      compactRange (p.2 (capLoop F.cap)) = compactRange (F.tour (capLoop F.cap))} :=
    (isClosed_eq (continuous_compactRange.comp (ht (capLoop F.cap)))
      continuous_const).measurableSet
  have ho : MeasurableSet {p : RawFrameCode F | p.1.homeo OnePoint.infty = OnePoint.infty} :=
    (isClosed_eq (continuous_homeoCode_eval.comp (continuous_fst.prodMk continuous_const))
      continuous_const).measurableSet
  simp only [ValidFrameCode, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter hi).inter (hs.inter ho)

def FrameCode := {p : RawFrameCode F // ValidFrameCode F p}
instance : MeasurableSpace (FrameCode F) :=
  inferInstanceAs (MeasurableSpace {p : RawFrameCode F // ValidFrameCode F p})
instance : StandardBorelSpace (FrameCode F) := (measurableSet_validFrameCode F).standardBorel

def FrameCode.frame (p : FrameCode F) : Frame D where
  cap := F.cap
  exact := F.exact
  place := F.place.trans p.1.1.homeo
  tour := p.1.2
  tour_spec := by
    intro i
    refine ⟨(p.2.1 i).1, ?_⟩
    have he := congrArg (fun K : Closeds Sphere => (K : Set Sphere)) (p.2.1 i).2
    change range (p.1.2 i) = range (p.1.1.homeo ∘ F.tour i) at he
    rw [he, range_comp, (F.tour_spec i).2, image_image]
    rfl
  seam := by
    have he := congrArg (fun K : Closeds Sphere => (K : Set Sphere)) (p.2.1 (capLoop F.cap)).2
    have hs := congrArg (fun K : Closeds Sphere => (K : Set Sphere)) p.2.2.1
    change range (p.1.2 (capLoop F.cap)) = range (p.1.1.homeo ∘ F.tour (capLoop F.cap)) at he
    change range (p.1.2 (capLoop F.cap)) = range (F.tour (capLoop F.cap)) at hs
    rw [range_comp, (F.tour_spec _).2, image_image] at he
    exact he.symm.trans (hs.trans ((F.tour_spec _).2.trans F.seam))
  outer := by
    change p.1.1.homeo (F.place (redPoint F.cap)) = OnePoint.infty
    rw [F.outer]
    exact p.2.2.2

theorem measurable_frame_eval (z : Cap F.cap) :
    Measurable fun p : FrameCode F => (p.frame F).place z :=
  continuous_homeoCode_eval.measurable.comp
    ((measurable_fst.comp measurable_subtype_coe).prodMk measurable_const)

theorem measurable_frame_tour (i : S09.SourceLoop (capSample F.cap)) :
    Measurable fun p : FrameCode F => (p.frame F).tour i :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)

theorem frameCode_surjective (G : Frame D) (hcap : G.cap = F.cap) :
    ∃ p : FrameCode F, p.frame F = G := by
  rcases G with ⟨J, hJ, H, tour, htour, hseam, houter⟩
  change J = F.cap at hcap
  subst J
  let q : RawFrameCode F := (homeoCode (F.place.symm.trans H), tour)
  have hr (i : S09.SourceLoop (capSample F.cap)) :
      range (changedTour F q i) = H ''
        ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val
          (ST1.representative F.cap.sample.1).2 i := by
    change range ((H ∘ F.place.symm) ∘ F.tour i) = _
    rw [range_comp, (F.tour_spec i).2, image_image]
    congr 1
    funext z
    exact congrArg H (F.place.symm_apply_apply z)
  have hq : ValidFrameCode F q := by
    refine ⟨fun i => ⟨(htour i).1, ?_⟩, ?_, ?_⟩
    · apply SetLike.coe_injective
      exact (htour i).2.trans (hr i).symm
    · apply SetLike.coe_injective
      exact ((htour _).2.trans hseam).trans ((F.tour_spec _).2.trans F.seam).symm
    · change H (F.place.symm OnePoint.infty) = OnePoint.infty
      have he : F.place.symm OnePoint.infty = redPoint F.cap := by
        rw [← F.outer, F.place.symm_apply_apply]
      rw [he]
      exact houter
  refine ⟨⟨q, hq⟩, ?_⟩
  have he : (FrameCode.frame F ⟨q, hq⟩).place = H := by
    apply Homeomorph.ext
    intro z
    exact congrArg H (F.place.symm_apply_apply z)
  change Frame.mk F.cap F.exact (F.place.trans (F.place.symm.trans H)) tour _ _ _ = _
  have he' : F.place.trans (F.place.symm.trans H) = H := he
  simp only [he']

#print axioms FrameCode.frame
#print axioms measurableSet_validFrameCode
end CriticalFK.P493
