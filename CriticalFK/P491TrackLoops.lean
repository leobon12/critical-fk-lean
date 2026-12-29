import CriticalFK.P491FaceStep

/-! Canonical central loops: their disjointness and their actual frontier occurrences. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 S08 S48 F14 I01

variable {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
  {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}
  (h : Track D T b w l c E) (hT : DiskEmbedding T.filling D T.dart)

lemma Track.face_avoids {i : ℕ} {side : Side} {runs : List ℕ}
    (hw : w[i]? = some (.face side runs)) :
    LoopAvoids ((h.face hw).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hw).1.le)) l := by
  let A := h.face hw
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  have hS := h.embedding hT hi.le
  apply loopAvoids_map (E i) hS
  intro a ha hq P hP v he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hP
  have hj' : j ≤ w.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    have := h.length
    omega
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact h.apart hT hji hi.le hj v a he.symm
  · obtain rfl := Option.some.inj (hj.symm.trans (h.face_child hw))
    exact (A.avoid_parts hS ha hq).1 v (hS.inj he)
  · obtain ⟨a',ha'⟩ := (h.later hij hj').2 P hj v
    obtain ⟨a',ha''⟩ := dart_cast A.next a'
    exact (A.avoid_parts hS ha hq).2 a' (hS.inj (he.trans (ha'.trans ha'')))

lemma Track.face_occ {x : FDisk} {b w l c E}
    (h : Track x.1 (wholePiece x.1) b w l c E) {i : ℕ} {side : Side} {runs : List ℕ}
    (hw : w[i]? = some (.face side runs)) (J : JoinedDisk x.1.1 x.1.2) (hJ : J.Exact)
    (k : Fin (runWord side runs).length) :
    ∃ a : DiskDart x.1.2,
      OccAt x b w (i+1)
        (outOcc (c i) runs.length (ct (runWord side runs) true (k.val+1)-1) side) a ∧
      origin J ((E i).dart ((h.face hw).equiv (.inr (k,true)))) = origin J a := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  let A := h.face hw
  have ht := h.turn (s := origin J) (origin_Turn hJ) hi.le
  obtain ⟨a,ha,he⟩ := A.vertex ht k
  have H := run_RW A.child.filling.2 A.outer.2 side A.positive A.childPer (by
    have hp : 2 ≤ (E i).filling.1 := by
      rw [h.per i hi.le]; unfold SideLengths.perimeter; omega
    have := A.outerPer
    omega)
  have hm := H.ct_pos (Nat.succ_pos k.val)
  have hm' : ct (runWord side runs) true (k.val+1) ≤ runs.length :=
    (ct_mono _ _ k.isLt).trans_eq (run_true side runs)
  have ho := (outOcc_spec A.lengths (A.per ▸ A.outerPer) hm hm').1
  exact ⟨(E (i+1)).dart a,h.occ hi ho ha,he⟩

lemma Track.face_injective {i j : ℕ} {si sj : Side} {ri rj : List ℕ}
    (hi : w[i]? = some (.face si ri)) (hj : w[j]? = some (.face sj rj))
    (he : (h.face hi).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hi).1.le) =
      (h.face hj).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hj).1.le)) : i = j := by
  suffices ∀ i j si sj ri rj (hi : w[i]? = some (.face si ri)) (hj : w[j]? = some (.face sj rj)),
      i < j → (h.face hi).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hi).1.le) ≠
        (h.face hj).diskLoop (h.embedding hT (List.getElem?_eq_some_iff.mp hj).1.le) by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (this i j si sj ri rj hi hj hij he).elim
    · exact hij
    · exact (this j i sj si rj ri hj hi hji he.symm).elim
  intro i j si sj ri rj hi hj hij he
  let A := h.face hi
  let B := h.face hj
  have hSi := h.embedding hT (List.getElem?_eq_some_iff.mp hi).1.le
  have hSj := h.embedding hT (List.getElem?_eq_some_iff.mp hj).1.le
  let z := B.equiv (.inr (B.zero,true))
  have hz := ring_crossed B.joined B.zero true
  have hx : hSi.loopMap (Quot.mk _ ⟨A.equiv (.inr (A.zero,true)),ring_crossed A.joined A.zero true⟩) =
      Quot.mk _ ⟨(E j).dart z,(hSj.cross z).mp hz⟩ := he
  obtain ⟨a,ha,hqa⟩ := hSi.loopMap_fiber _ ⟨(E j).dart z,(hSj.cross z).mp hz⟩ hx
  obtain ⟨a',ha'⟩ := (h.later hij (List.getElem?_eq_some_iff.mp hj).1.le).1 z
  obtain ⟨a',ha''⟩ := dart_cast A.next a'
  exact (A.avoid_parts hSi a.property hqa).2 a' (hSi.inj (ha.symm.trans (ha'.trans ha'')))

end CriticalFK.P491.R
