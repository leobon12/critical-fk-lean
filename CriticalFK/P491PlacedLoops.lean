import CriticalFK.P491ChildTrace
import CriticalFK.P491LoopPerimeters
import CriticalFK.P491Flags
import CriticalFK.P263Tours

/-! Loop tours transported by the exact child interface correspondence. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open S48 ST1 S03 P70 P84

variable {D E : S08.Filling}

def frameTraceTour (F : Frame D) (i : S09.SourceLoop (capSample F.cap)) :
    C(ST3.LoopCircle, LoopTrace (representative F.cap.sample.1) i) :=
  by
    refine ⟨fun t => ⟨F.place.symm (F.tour i t), ?_⟩, ?_⟩
    · have ht : F.tour i t ∈ range (F.tour i) := mem_range_self t
      rw [(F.tour_spec i).2] at ht
      obtain ⟨z, hz, he⟩ := ht
      rw [← he, Homeomorph.symm_apply_apply]
      exact hz
    · exact (F.place.symm.continuous.comp (F.tour i).continuous).subtype_mk _

lemma frameTraceTour_injective (F : Frame D) (i : S09.SourceLoop (capSample F.cap)) :
    Function.Injective (frameTraceTour F i) := by
  intro s t h
  apply (F.tour_spec i).1
  exact F.place.symm.injective (congrArg Subtype.val h)

lemma frameTraceTour_surjective (F : Frame D) (i : S09.SourceLoop (capSample F.cap)) :
    Function.Surjective (frameTraceTour F i) := by
  intro z
  have hz : F.place z.val ∈ range (F.tour i) := by
    rw [(F.tour_spec i).2]; exact ⟨z.val, z.property, rfl⟩
  obtain ⟨t, ht⟩ := hz
  exact ⟨t, Subtype.ext (by change F.place.symm (F.tour i t) = z.val; rw [ht]; simp)⟩

def placedTour (F : Frame D) (H : Frame E)
    {i : S09.SourceLoop (capSample F.cap)} {j : S09.SourceLoop (capSample H.cap)}
    (e : InterfaceIso (representative F.cap.sample.1) (representative H.cap.sample.1) i j) :
    ST3.ParametrizedLoop :=
  ⟨fun t => H.place (e.traceHomeomorph (frameTraceTour F i t)).val,
    H.place.continuous.comp (continuous_subtype_val.comp
      (e.traceHomeomorph.continuous.comp (frameTraceTour F i).continuous))⟩

lemma placedTour_injective (F : Frame D) (H : Frame E)
    {i : S09.SourceLoop (capSample F.cap)} {j : S09.SourceLoop (capSample H.cap)}
    (e : InterfaceIso (representative F.cap.sample.1) (representative H.cap.sample.1) i j) :
    Function.Injective (placedTour F H e) :=
  H.place.injective.comp (Subtype.val_injective.comp
    (e.traceHomeomorph.injective.comp (frameTraceTour_injective F i)))

lemma placedTour_range (F : Frame D) (H : Frame E)
    {i : S09.SourceLoop (capSample F.cap)} {j : S09.SourceLoop (capSample H.cap)}
    (e : InterfaceIso (representative F.cap.sample.1) (representative H.cap.sample.1) i j) :
    range (placedTour F H e) = range (H.tour j) := by
  rw [(H.tour_spec j).2]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (e.traceHomeomorph (frameTraceTour F i t)).property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := frameTraceTour_surjective F i (e.traceHomeomorph.symm ⟨z,hz⟩)
    refine ⟨t, ?_⟩
    change H.place (e.traceHomeomorph (frameTraceTour F i t)).val = _
    rw [ht, Homeomorph.apply_symm_apply]

lemma placedTour_loop (F : Frame D) (H : Frame E)
    {i : S09.SourceLoop (capSample F.cap)} {j : S09.SourceLoop (capSample H.cap)}
    (e : InterfaceIso (representative F.cap.sample.1) (representative H.cap.sample.1) i j) :
    ST3.loopOf (placedTour F H e) = ST3.loopOf (H.tour j) :=
  P192.loopOf_eq_of_range (placedTour_injective F H e) (H.tour_spec j).1 (placedTour_range F H e)

lemma frame_trace_disc (hcap : CapSphere) (F : Frame D)
    {i : S09.SourceLoop (capSample F.cap)} (hi : i ≠ capLoop F.cap) :
    range (F.tour i) ⊆ closedDisc := by
  rw [(F.tour_spec i).2]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, ht, s, hs⟩ := hz
  subst z
  obtain ⟨a, -, ha⟩ := flag_inner F (t := t) (by simpa only [ht] using hi)
  apply cell_disc hcap (frame_pos F) F a
  exact ⟨_, flag_cell F.cap ha _, rfl⟩

lemma childLoop_perimeters (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) (i : S09.SourceLoop (capSample F.cap))
    (hi : i ≠ capLoop F.cap) :
    (bluePerimeter (representative F.cap.sample.1) i =
      bluePerimeter (representative H.cap.sample.1) (childLoop P hP F H i) ∧
     redPerimeter (representative F.cap.sample.1) i =
      redPerimeter (representative H.cap.sample.1) (childLoop P hP F H i)) ∨
    (bluePerimeter (representative F.cap.sample.1) i =
      redPerimeter (representative H.cap.sample.1) (childLoop P hP F H i) ∧
     redPerimeter (representative F.cap.sample.1) i =
      bluePerimeter (representative H.cap.sample.1) (childLoop P hP F H i)) :=
  (childInterfaceIso P hP F H i hi).perimeters (childFlag_first P hP F H i hi)

end CriticalFK.P491
