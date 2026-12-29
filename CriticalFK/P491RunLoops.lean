import CriticalFK.P491StepLoops

/-! Classification of all loops of an exploration by a piece or a discovered ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 S03 P84

namespace DiskEmbedding
variable {D E B : S08.Filling} {f g : DiskDart D.2 → DiskDart E.2}

lemma loopMap_congr (hf : DiskEmbedding D E f) (hg : DiskEmbedding D E g)
    (he : ∀ a, f a = g a) (i : DiskLoops D.2) : hf.loopMap i = hg.loopMap i := by
  have hfg : f = g := funext he
  subst g
  rfl

lemma loopMap_comp (hf : DiskEmbedding D E f) {g : DiskDart E.2 → DiskDart B.2}
    (hg : DiskEmbedding E B g) (i : DiskLoops D.2) :
    (hf.comp hg).loopMap i = hg.loopMap (hf.loopMap i) := by
  induction i using Quot.inductionOn with | h a => rfl

lemma loopMap_surjective (hf : DiskEmbedding D E f) (hs : Function.Surjective f) :
    Function.Surjective hf.loopMap := by
  intro i
  induction i using Quot.inductionOn with | h a =>
    obtain ⟨b,hb⟩ := hs a.val
    have hcr : diskCrossed D.2 b := (hf.cross b).mpr (hb.symm ▸ a.property)
    exact ⟨Quot.mk _ ⟨b,hcr⟩, congrArg (Quot.mk _) (Subtype.ext hb)⟩
end DiskEmbedding

/-- A central loop with its exact face-surgery coordinates in the parent. -/
def FaceLoopAt (D : S08.Filling) (C : Piece D) (s : F14.Side) (runs : List ℕ)
    (q : DiskLoops D.2) : Prop :=
  ∃ (B E : S08.Filling) (f : DiskDart B.2 → DiskDart D.2)
    (hf : DiskEmbedding B D f)
    (e : I01.FaceDart C.filling.2 E.2 (I01.runWord s runs).length ≃ DiskDart B.2)
    (he : IsJoin B (I01.faceFlip C.filling.2 E.2)
      (I01.faceNext C.filling.2 E.2 (I01.runWord s runs))
      (I01.faceCrossed C.filling.2 E.2) (.inl (.inr false)) e)
    (k : Fin (I01.runWord s runs).length),
    (∀ a, C.dart a = f (e (.inl (.inl (.inl a))))) ∧
    q = hf.loopMap (Quot.mk _ ⟨e (.inr (k,true)), ring_crossed he k true⟩)

lemma faceLoopAt_under {D : S08.Filling} (E : Piece D)
    (hE : DiskEmbedding E.filling D E.dart) {C : Piece E.filling}
    {s runs q} (h : FaceLoopAt E.filling C s runs q) :
    FaceLoopAt D (E.under C) s runs (hE.loopMap q) := by
  obtain ⟨B,R,f,hf,e,he,k,hC,rfl⟩ := h
  refine ⟨B,R,E.dart ∘ f,hf.comp hE,e,he,k,?_,?_⟩
  · intro a; exact congrArg E.dart (hC a)
  · exact (hf.loopMap_comp hE _).symm

lemma runWord_pos {runs : List ℕ} (h : 0 < runs.length) (s : F14.Side) :
    0 < (I01.runWord s runs).length := by
  have hp : ∀ l : List ℕ, 0 < l.length →
      0 < ((l.map fun r => true :: List.replicate r false).flatten).length := by
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a l => simp
  unfold I01.runWord
  split_ifs
  · exact hp runs h
  · exact hp runs.reverse (by simpa using h)

lemma attach_darts_disjoint {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) : ∀ a b, C.dart a ≠ E.dart b := by
  cases s with
  | bridge side j =>
    cases side <;> obtain ⟨_,E₀,r,e,_,_,_,hC,hE⟩ := h <;>
      intro a b hab <;> rw [hC,hE] at hab <;> have hx := e.injective hab <;> cases hx
  | face side runs =>
    obtain ⟨_,_,E₀,r,e,_,_,_,hC,hE⟩ := h
    intro a b hab
    rw [hC,hE] at hab
    have hx := e.injective hab
    cases hx

lemma attach_loop_cases {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) (q : DiskLoops D.2) :
    (∃ i, (attach_embedding h).1.loopMap i = q) ∨
    (∃ i, (attach_embedding h).2.loopMap i = q) ∨
    ∃ side runs, s = .face side runs ∧ FaceLoopAt D C side runs q := by
  have hC := (attach_embedding h).1
  have hE := (attach_embedding h).2
  cases s with
  | bridge side j =>
    cases side <;> obtain ⟨_,E₀,r,e,hr,_,he,hc,hd⟩ := h
    · obtain ⟨i,hi⟩ := (bridgeLoops he).surjective q
      rcases i with i | i
      · left
        exact ⟨i,(hC.loopMap_congr (bridge_left_embedding he) hc i).trans hi⟩
      · obtain ⟨i',rfl⟩ := (reroot_embedding hr).loopMap_surjective r.surjective i
        right; left
        refine ⟨i',?_⟩
        exact (hE.loopMap_congr ((reroot_embedding hr).comp (bridge_right_embedding he))
          hd i').trans (((reroot_embedding hr).loopMap_comp (bridge_right_embedding he) i').trans hi)
    · obtain ⟨i,hi⟩ := (bridgeLoops he).surjective q
      rcases i with i | i
      · obtain ⟨i',rfl⟩ := (reroot_embedding hr).loopMap_surjective r.surjective i
        right; left
        refine ⟨i',?_⟩
        exact (hE.loopMap_congr ((reroot_embedding hr).comp (bridge_left_embedding he))
          hd i').trans (((reroot_embedding hr).loopMap_comp (bridge_left_embedding he) i').trans hi)
      · left
        exact ⟨i,(hC.loopMap_congr (bridge_right_embedding he) hc i).trans hi⟩
  | face side runs =>
    obtain ⟨hlen,_,E₀,r,e,hr,_,he,hc,hd⟩ := h
    let k : Fin (I01.runWord side runs).length := ⟨0,runWord_pos hlen side⟩
    rcases face_loops_cover he k q with ⟨i,hi⟩ | ⟨i,hi⟩ | hi
    · left
      exact ⟨i,(hC.loopMap_congr (face_left_embedding he) hc i).trans hi⟩
    · obtain ⟨i',rfl⟩ := (reroot_embedding hr).loopMap_surjective r.surjective i
      right; left
      refine ⟨i',?_⟩
      exact (hE.loopMap_congr ((reroot_embedding hr).comp (face_right_embedding he))
        hd i').trans (((reroot_embedding hr).loopMap_comp (face_right_embedding he) i').trans hi)
    · right; right
      refine ⟨side,runs,rfl,D,E₀,id,?_,e,he,k,hc,?_⟩
      · exact ⟨Function.injective_id,fun _ => rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩
      · convert hi using 1
        induction q' : (Quot.mk _ ⟨e (.inr (k,true)), ring_crossed he k true⟩ : DiskLoops D.2)
          using Quot.inductionOn with | h a => rfl

lemma run_loop_cases {D : S08.Filling} {E : Piece D} {b w l}
    (hr : Run D E b w l) (hE : DiskEmbedding E.filling D E.dart) (q : DiskLoops E.filling.2) :
    (∃ (P : Piece D) (hP : P ∈ l) (i : DiskLoops P.filling.2),
      (run_embedding hr hE P hP).loopMap i = hE.loopMap q) ∨
    ∃ (k : ℕ) (P : Piece D) (s : F14.Side) (runs : List ℕ),
      l[k]? = some P ∧ w[k]? = some (.face s runs) ∧
      FaceLoopAt D P s runs (hE.loopMap q) := by
  induction hr with
  | stop E b hb =>
    exact Or.inl ⟨E,by simp,q,rfl⟩
  | step E b c a w l C R hEc hc hC hA hR ih =>
    rcases attach_loop_cases hA q with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨s,runs,rfl,hi⟩
    · left
      refine ⟨E.under C,by simp,i,?_⟩
      rw [← hi, ← DiskEmbedding.loopMap_comp]
      rfl
    · have hRi := ih ((attach_embedding hA).2.comp hE) i
      have heq : ((attach_embedding hA).2.comp hE).loopMap i = hE.loopMap q := by
        rw [(attach_embedding hA).2.loopMap_comp hE,hi]
      rcases hRi with ⟨P,hP,j,hj⟩ | ⟨k,P,s,runs,hP,hw,hF⟩
      · left
        exact ⟨P,List.mem_cons_of_mem _ hP,j,hj.trans heq⟩
      · right
        exact ⟨k+1,P,s,runs,by simpa using hP,by simpa using hw,heq ▸ hF⟩
    · right
      exact ⟨0,E.under C,s,runs,rfl,rfl,faceLoopAt_under E hE hi⟩

end CriticalFK.P491
