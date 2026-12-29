import CriticalFK.P491RingVertex

/-! Every loop belongs to a listed piece or to the canonical ring of a face step. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S03 S08 S48 F14 I01

lemma piece_loop_cast {D : Filling} {P Q : Piece D} (he : P = Q)
    (hP : DiskEmbedding P.filling D P.dart) (hQ : DiskEmbedding Q.filling D Q.dart)
    (q : DiskLoops P.filling.2) : ∃ q', hP.loopMap q = hQ.loopMap q' := by
  subst Q
  exact ⟨q,rfl⟩

namespace R
variable {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
  {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}

lemma Track.cover (h : Track D T b w l c E)
    (hT : DiskEmbedding T.filling D T.dart)
    (hP : ∀ P ∈ l, DiskEmbedding P.filling D P.dart)
    {i : ℕ} (hi : i ≤ w.length) (q : DiskLoops (E i).filling.2) :
    (∃ (P : Piece D) (hp : P ∈ l) (q' : DiskLoops P.filling.2), (hP P hp).loopMap q' = (h.embedding hT hi).loopMap q) ∨
    ∃ (j : ℕ) (side : Side) (runs : List ℕ) (hw : w[j]? = some (.face side runs)),
      (h.face hw).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hw).1.le) =
        (h.embedding hT hi).loopMap q := by
  suffices ∀ k i (hi : i ≤ w.length), i+k = w.length → ∀ q : DiskLoops (E i).filling.2,
      (∃ (P : Piece D) (hp : P ∈ l) (q' : DiskLoops P.filling.2), (hP P hp).loopMap q' = (h.embedding hT hi).loopMap q) ∨
      ∃ (j : ℕ) (side : Side) (runs : List ℕ) (hw : w[j]? = some (.face side runs)),
        (h.face hw).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hw).1.le) =
          (h.embedding hT hi).loopMap q from
    this (w.length-i) i hi (by omega) q
  intro k
  induction k with
  | zero =>
    intro i hi he q
    have he : i = w.length := by omega
    have hp : E i ∈ l := he ▸ List.mem_of_getElem? h.last
    exact .inl ⟨E i,hp,q,rfl⟩
  | succ k ih =>
    intro i hi he q
    have hi' : i < w.length := by omega
    have hi1 : i+1 ≤ w.length := by omega
    have child (C : Piece (E i).filling) (hC : l[i]? = some ((E i).under C))
        (hc : DiskEmbedding C.filling (E i).filling C.dart) {r : DiskLoops C.filling.2}
        (hr : hc.loopMap r = q) :
        ∃ (P : Piece D) (hp : P ∈ l) (q' : DiskLoops P.filling.2), (hP P hp).loopMap q' = (h.embedding hT hi).loopMap q := by
      refine ⟨(E i).under C,List.mem_of_getElem? hC,r,?_⟩
      rw [← hr,← hc.loopMap_comp]
      rfl
    have tail (Q : Piece (E i).filling) (hQ : E (i+1) = (E i).under Q)
        (hc : DiskEmbedding Q.filling (E i).filling Q.dart) {r : DiskLoops Q.filling.2}
        (hr : hc.loopMap r = q) :
        ∃ r' : DiskLoops (E (i+1)).filling.2,
          (h.embedding hT hi1).loopMap r' = (h.embedding hT hi).loopMap q := by
      obtain ⟨r',hr'⟩ := piece_loop_cast hQ.symm (hc.comp (h.embedding hT hi))
        (h.embedding hT hi1) r
      exact ⟨r',hr'.symm.trans ((hc.loopMap_comp _ _).trans (congrArg _ hr))⟩
    have finish (Q : Piece (E i).filling) (hQ : E (i+1) = (E i).under Q)
        (hc : DiskEmbedding Q.filling (E i).filling Q.dart) {r : DiskLoops Q.filling.2}
        (hr : hc.loopMap r = q) :
        (∃ (P : Piece D) (hp : P ∈ l) (q' : DiskLoops P.filling.2),
          (hP P hp).loopMap q' = (h.embedding hT hi).loopMap q) ∨
        ∃ (j : ℕ) (side : Side) (runs : List ℕ) (hw : w[j]? = some (.face side runs)),
          (h.face hw).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hw).1.le) =
            (h.embedding hT hi).loopMap q := by
      obtain ⟨r',hr'⟩ := tail Q hQ hc hr
      have hh := ih (i+1) hi1 (by omega) r'
      rw [hr'] at hh
      exact hh
    cases hw : w[i] with
    | bridge side m =>
      obtain ⟨C,Q,hC,hQ,_,_,ha⟩ := h.step i hi'
      rw [hw] at ha
      rcases attach_loop_cases ha q with ⟨r,hr⟩ | ⟨r,hr⟩ | ⟨s,r,hs,_⟩
      · exact .inl (child C hC (attach_embedding ha).1 hr)
      · exact finish Q hQ (attach_embedding ha).2 hr
      · cases hs
    | face side runs =>
      have hw' : w[i]? = some (.face side runs) := (List.getElem?_eq_getElem hi').trans (congrArg some hw)
      let A := h.face hw'
      rcases A.cover q with ⟨r,hr⟩ | ⟨r,hr⟩ | hr
      · exact .inl (child A.child (h.face_child hw') (attach_embedding A.attach).1 hr)
      · exact finish A.tail A.next (attach_embedding A.attach).2 hr
      · exact .inr ⟨i,side,runs,hw',congrArg (h.embedding hT hi).loopMap hr.symm⟩

end R
end CriticalFK.P491
