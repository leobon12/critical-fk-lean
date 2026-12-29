import CriticalFK.P491SameFlags
import CriticalFK.P491TraceIso

/-! The canonical homeomorphism between an interior child loop and its parent loop. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 ST1 S03 P70 P84

variable {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
  (F : Frame P.filling) (H : Frame D)
  (i : S09.SourceLoop (capSample F.cap)) (hi : i ≠ capLoop F.cap)

def childFlag (t : LoopFlags (representative F.cap.sample.1) i) :
    Flag (ST4.size H.cap.index) :=
  (sameFlag_exists P hP F H (t := t.val) (by simpa only [t.property] using hi)).choose

lemma childFlag_spec (t : LoopFlags (representative F.cap.sample.1) i) :
    SameFlag H.cap P F.cap t.val (childFlag P hP F H i hi t) :=
  (sameFlag_exists P hP F H (t := t.val) (by simpa only [t.property] using hi)).choose_spec

lemma childFlag_component (t : LoopFlags (representative F.cap.sample.1) i) :
    comp (representative H.cap.sample.1) (childFlag P hP F H i hi t) = childLoop P hP F H i := by
  rw [← childLoop_flag P hP F H (childFlag_spec P hP F H i hi t), t.property]

lemma childFlag_injective : Function.Injective (childFlag P hP F H i hi) := by
  intro t u htu
  obtain ⟨a, ha, ha'⟩ := childFlag_spec P hP F H i hi t
  obtain ⟨b, hb, hb'⟩ := childFlag_spec P hP F H i hi u
  rw [htu] at ha'
  have he := hP.inj (Sum.inl.inj (Sum.inl.inj (ha'.symm.trans hb')))
  apply Subtype.ext
  apply Sum.inl.inj
  apply F.cap.darts.injective
  rw [ha, hb, he]

def childFlagEquiv : LoopFlags (representative F.cap.sample.1) i ≃
    LoopFlags (representative H.cap.sample.1) (childLoop P hP F H i) :=
  Equiv.ofBijective (fun t => ⟨childFlag P hP F H i hi t, childFlag_component P hP F H i hi t⟩)
    ⟨fun t u h => childFlag_injective P hP F H i hi (congrArg Subtype.val h), by
      intro t'
      obtain ⟨t, ht, htt⟩ := childLoop_flag_preimage P hP F H hi t'.property
      exact ⟨⟨t, ht⟩, Subtype.ext
        (sameFlag_unique P F H (childFlag_spec P hP F H i hi ⟨t, ht⟩) htt)⟩⟩

def childInterfaceIso : InterfaceIso (representative F.cap.sample.1)
    (representative H.cap.sample.1) i (childLoop P hP F H i) where
  flags := childFlagEquiv P hP F H i hi
  link t := Subtype.ext (sameFlag_unique P F H (childFlag_spec P hP F H i hi (loopLink t))
    (sameFlag_link P hP F H (childFlag_spec P hP F H i hi t)))
  seam t := Subtype.ext (sameFlag_unique P F H (childFlag_spec P hP F H i hi (loopSeam t))
    (sameFlag_seam P hP F H (childFlag_spec P hP F H i hi t)))

lemma childFlag_first (t : LoopFlags (representative F.cap.sample.1) i) :
    firstFlag (representative F.cap.sample.1) t.val ↔
      firstFlag (representative H.cap.sample.1) (childFlag P hP F H i hi t) :=
  sameFlag_first P hP F H (childFlag_spec P hP F H i hi t)

end CriticalFK.P491
