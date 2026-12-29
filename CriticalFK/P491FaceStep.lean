import CriticalFK.P491OuterVertex
import CriticalFK.P491RingCircle
import CriticalFK.P491RingPerimeters

/-! A face step in the coordinates of its actual surviving disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S03 S08 S48 F14 I01

structure FaceStep {D : Filling} (S N : Piece D) (c c' : SideLengths)
    (side : Side) (runs : List ℕ) where
  child : Piece S.filling
  tail : Piece S.filling
  next : N = S.under tail
  per : S.filling.1 = c.perimeter
  lengths : lengthStep c (.face side runs) = some c'
  positive : 0 < runs.length
  childPer : child.filling.1 = runs.sum
  outer : Filling
  reroot : DiskDart tail.filling.2 ≃ DiskDart outer.2
  equiv : FaceDart child.filling.2 outer.2 (runWord side runs).length ≃ DiskDart S.filling.2
  rooted : IsReroot tail.filling outer (newRoot outer.1 (.face side runs)) reroot
  outerPer : outer.1 + 2 = S.filling.1 + runs.length
  joined : IsJoin S.filling (faceFlip child.filling.2 outer.2)
    (faceNext child.filling.2 outer.2 (runWord side runs))
    (faceCrossed child.filling.2 outer.2) (.inl (.inr false)) equiv
  childDart : ∀ a, child.dart a = equiv (.inl (.inl (.inl a)))
  tailDart : ∀ a, tail.dart a = equiv (.inl (.inl (.inr (reroot a))))

namespace FaceStep
variable {D : Filling} {S N : Piece D} {c c' : SideLengths} {side : Side} {runs : List ℕ}
  (A : FaceStep S N c c' side runs)

def zero : Fin (runWord side runs).length := ⟨0,runWord_pos A.positive side⟩

def diskLoop (hS : DiskEmbedding S.filling D S.dart) : DiskLoops D.2 :=
  hS.loopMap (Quot.mk _ ⟨A.equiv (.inr (A.zero,true)),ring_crossed A.joined A.zero true⟩)

def loop (hS : DiskEmbedding S.filling D S.dart) (H : Frame D) : S09.SourceLoop (capSample H.cap) :=
  centralLoop A.joined hS H A.zero

lemma attach : Attach S.filling (.face side runs) A.child A.tail :=
  ⟨A.positive,A.childPer,A.outer,A.reroot,A.equiv,A.rooted,A.outerPer,
    A.joined,A.childDart,A.tailDart⟩

lemma vertex {β : Type*} {s : DiskDart D.2 → β}
    (hs : R.Turn S.filling (s ∘ S.dart)) (i : Fin (runWord side runs).length) :
    ∃ a : DiskDart N.filling.2,
      boundaryDart N.filling.2
        (occSlot c' (R.outOcc c runs.length (R.ct (runWord side runs) true (i.val+1)-1) side)) = some a ∧
      s (S.dart (A.equiv (.inr (i,true)))) = s (N.dart a) := by
  obtain ⟨a,ha,he⟩ := R.outer_vertex A.per A.lengths A.positive A.childPer A.rooted A.outerPer A.joined hs i
  have hb : boundaryDart A.tail.filling.2
      (occSlot c' (R.outOcc c runs.length (R.ct (runWord side runs) true (i.val+1)-1) side)) = some a := ha
  have hv : s (S.dart (A.equiv (.inr (i,true)))) = s (S.dart (A.tail.dart a)) := by
    rw [A.tailDart]; exact he
  let Q : Piece D → Prop := fun P => ∃ a : DiskDart P.filling.2,
    boundaryDart P.filling.2
      (occSlot c' (R.outOcc c runs.length (R.ct (runWord side runs) true (i.val+1)-1) side)) = some a ∧
    s (S.dart (A.equiv (.inr (i,true)))) = s (P.dart a)
  exact (congrArg Q A.next).mpr ⟨a,hb,hv⟩

lemma avoid_parts (hS : DiskEmbedding S.filling D S.dart)
    {a : DiskDart S.filling.2} (ha : diskCrossed S.filling.2 a)
    (hq : (Quot.mk _ ⟨a,ha⟩ : DiskLoops S.filling.2) =
      Quot.mk _ ⟨A.equiv (.inr (A.zero,true)),ring_crossed A.joined A.zero true⟩) :
    (∀ b, a ≠ A.child.dart b) ∧ (∀ b, a ≠ A.tail.dart b) := by
  have hh := face_loop_avoids A.joined A.zero a ha hq
  exact ⟨fun b => by rw [A.childDart]; exact hh.1 b,
    fun b => by rw [A.tailDart]; exact hh.2 (A.reroot b)⟩

lemma cover (q : DiskLoops S.filling.2) :
    (∃ i, (attach_embedding A.attach).1.loopMap i = q) ∨
    (∃ i, (attach_embedding A.attach).2.loopMap i = q) ∨
    q = Quot.mk _ ⟨A.equiv (.inr (A.zero,true)),ring_crossed A.joined A.zero true⟩ := by
  rcases face_loops_cover A.joined A.zero q with ⟨i,hi⟩ | ⟨i,hi⟩ | hi
  · exact .inl ⟨i,((attach_embedding A.attach).1.loopMap_congr
      (face_left_embedding A.joined) A.childDart i).trans hi⟩
  · obtain ⟨i',rfl⟩ := (reroot_embedding A.rooted).loopMap_surjective A.reroot.surjective i
    exact .inr (.inl ⟨i',((attach_embedding A.attach).2.loopMap_congr
      ((reroot_embedding A.rooted).comp (face_right_embedding A.joined)) A.tailDart i').trans
      (((reroot_embedding A.rooted).loopMap_comp (face_right_embedding A.joined) i').trans hi)⟩)
  · exact .inr (.inr hi)

end FaceStep

namespace R
variable {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
  {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}

lemma Track.face_exists (h : Track D T b w l c E) {i : ℕ} {side : Side} {runs : List ℕ}
    (hw : w[i]? = some (.face side runs)) :
    ∃ A : FaceStep (E i) (E (i+1)) (c i) (c (i+1)) side runs,
      l[i]? = some ((E i).under A.child) := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  have heq := (List.getElem?_eq_some_iff.mp hw).2
  obtain ⟨C,E',hC,hE,hc,_,hA⟩ := h.step i hi
  rw [heq] at hc hA
  obtain ⟨h0,hCp,E₀,r,e,hr,hq,hj,hCd,hEd⟩ := hA
  exact ⟨⟨C,E',hE,h.per i hi.le,hc,h0,hCp,E₀,r,e,hr,hq,hj,hCd,hEd⟩,hC⟩

def Track.face (h : Track D T b w l c E) {i : ℕ} {side : Side} {runs : List ℕ}
    (hw : w[i]? = some (.face side runs)) : FaceStep (E i) (E (i+1)) (c i) (c (i+1)) side runs :=
  (h.face_exists hw).choose

lemma Track.face_child (h : Track D T b w l c E) {i : ℕ} {side : Side} {runs : List ℕ}
    (hw : w[i]? = some (.face side runs)) :
    l[i]? = some ((E i).under (h.face hw).child) := (h.face_exists hw).choose_spec

end R
end CriticalFK.P491
