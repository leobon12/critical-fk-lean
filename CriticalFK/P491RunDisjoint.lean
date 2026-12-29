import CriticalFK.P491RingFlags

/-! Discovered central loops do not use any dart of a listed piece. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 S03 P84

lemma run_darts_factor {D : S08.Filling} {T : Piece D} {b w l}
    (hr : Run D T b w l) :
    ∀ P ∈ l, ∀ a, ∃ c, T.dart c = P.dart a := by
  induction hr with
  | stop T b h =>
    intro P hP a
    have h : P = T := by simpa using hP
    subst P
    exact ⟨a,rfl⟩
  | step T b c s w l C E hT hc hC hA hr ih =>
    intro P hP a
    rcases List.mem_cons.mp hP with rfl | hP
    · exact ⟨C.dart a,rfl⟩
    · obtain ⟨d,hd⟩ := ih P hP a
      exact ⟨E.dart d,hd⟩

/-- Every crossed dart representing the loop avoids every listed piece. -/
def LoopAvoids {D : S08.Filling} (q : DiskLoops D.2) (l : List (Piece D)) : Prop :=
  ∀ a (ha : diskCrossed D.2 a), (Quot.mk _ ⟨a,ha⟩ : DiskLoops D.2) = q →
    ∀ P ∈ l, ∀ b, a ≠ P.dart b

lemma face_loop_avoids {D E B : S08.Filling} {w : List Bool}
    {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
    (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
      (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)
    (k : Fin w.length) (a : DiskDart B.2) (ha : diskCrossed B.2 a)
    (hq : (Quot.mk _ ⟨a,ha⟩ : DiskLoops B.2) =
      Quot.mk _ ⟨e (.inr (k,true)), ring_crossed he k true⟩) :
    (∀ b, a ≠ e (.inl (.inl (.inl b)))) ∧ (∀ b, a ≠ e (.inl (.inl (.inr b)))) := by
  obtain ⟨i,c,hc⟩ := face_loop_fiber he k ⟨a,ha⟩ hq
  change a = _ at hc
  constructor <;> intro b hb <;> rw [hc] at hb <;> have hx := e.injective hb <;> cases hx

lemma loopAvoids_map {D : S08.Filling} (E : Piece D)
    (hE : DiskEmbedding E.filling D E.dart) {q : DiskLoops E.filling.2}
    {l : List (Piece D)}
    (h : ∀ a (ha : diskCrossed E.filling.2 a),
      (Quot.mk _ ⟨a,ha⟩ : DiskLoops E.filling.2) = q →
      ∀ P ∈ l, ∀ b, E.dart a ≠ P.dart b) : LoopAvoids (hE.loopMap q) l := by
  intro a ha hq P hP b
  obtain ⟨a',ha',hq'⟩ := hE.loopMap_fiber q ⟨a,ha⟩ hq.symm
  change a = E.dart a'.val at ha'
  rw [ha']
  exact h a'.val a'.property hq' P hP b

lemma attach_loop_cases_avoids {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) (q : DiskLoops D.2) :
    (∃ i, (attach_embedding h).1.loopMap i = q) ∨
    (∃ i, (attach_embedding h).2.loopMap i = q) ∨
    ∃ side runs, s = .face side runs ∧ FaceLoopAt D C side runs q ∧
      LoopAvoids q [C,E] := by
  rcases attach_loop_cases h q with hi | hi | ⟨side,runs,rfl,hi⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · have hA := h
    obtain ⟨hlen,_,E₀,r,e,hr,_,he,hc,hd⟩ := hA
    let k : Fin (I01.runWord side runs).length := ⟨0,runWord_pos hlen side⟩
    rcases face_loops_cover he k q with ⟨i,hi'⟩ | ⟨i,hi'⟩ | hi'
    · left
      exact ⟨i,((attach_embedding h).1.loopMap_congr (face_left_embedding he) hc i).trans hi'⟩
    · obtain ⟨i',rfl⟩ := (reroot_embedding hr).loopMap_surjective r.surjective i
      right; left
      exact ⟨i',((attach_embedding h).2.loopMap_congr
        ((reroot_embedding hr).comp (face_right_embedding he)) hd i').trans
        (((reroot_embedding hr).loopMap_comp (face_right_embedding he) i').trans hi')⟩
    · right; right
      refine ⟨side,runs,rfl,hi,?_⟩
      intro a ha hq P hP b
      have hh := face_loop_avoids he k a ha (hq.trans hi')
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · rw [hc]; exact hh.1 b
      · rw [hd]; exact hh.2 (r b)

lemma run_loop_cases_avoids {D : S08.Filling} {E : Piece D} {b w l}
    (hr : Run D E b w l) (hE : DiskEmbedding E.filling D E.dart) (q : DiskLoops E.filling.2) :
    (∃ (P : Piece D) (hP : P ∈ l) (i : DiskLoops P.filling.2),
      (run_embedding hr hE P hP).loopMap i = hE.loopMap q) ∨
    ∃ (k : ℕ) (P : Piece D) (s : F14.Side) (runs : List ℕ),
      l[k]? = some P ∧ w[k]? = some (.face s runs) ∧
      FaceLoopAt D P s runs (hE.loopMap q) ∧ LoopAvoids (hE.loopMap q) l := by
  induction hr with
  | stop E b hb => exact Or.inl ⟨E,by simp,q,rfl⟩
  | step E b c a w l C R hEc hc hC hA hR ih =>
    rcases attach_loop_cases_avoids hA q with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨s,runs,rfl,hi,havoid⟩
    · left
      refine ⟨E.under C,by simp,i,?_⟩
      rw [← hi, ← DiskEmbedding.loopMap_comp]
      rfl
    · have hRi := ih ((attach_embedding hA).2.comp hE) i
      have heq : ((attach_embedding hA).2.comp hE).loopMap i = hE.loopMap q := by
        rw [(attach_embedding hA).2.loopMap_comp hE,hi]
      rcases hRi with ⟨P,hP,j,hj⟩ | ⟨k,P,s,runs,hP,hw,hF,hV⟩
      · exact Or.inl ⟨P,List.mem_cons_of_mem _ hP,j,hj.trans heq⟩
      · right
        refine ⟨k+1,P,s,runs,by simpa using hP,by simpa using hw,heq ▸ hF,?_⟩
        rw [← heq]
        intro z hz hq Q hQ v
        rcases List.mem_cons.mp hQ with rfl | hQ
        · obtain ⟨d,hd,_⟩ := ((attach_embedding hA).2.comp hE).loopMap_fiber i ⟨z,hz⟩ hq.symm
          intro hh
          have hh' := hE.inj (hd.symm.trans hh)
          exact attach_darts_disjoint hA v d.val hh'.symm
        · exact hV z hz hq Q hQ v
    · right
      refine ⟨0,E.under C,s,runs,rfl,rfl,faceLoopAt_under E hE hi,?_⟩
      apply loopAvoids_map E hE
      intro z hz hq P hP v heq
      rcases List.mem_cons.mp hP with rfl | hP
      · exact havoid z hz hq C (by simp) v (hE.inj heq)
      · obtain ⟨d,hd⟩ := run_darts_factor hR P hP v
        exact havoid z hz hq R (by simp) d (hE.inj (heq.trans hd.symm))

end CriticalFK.P491
