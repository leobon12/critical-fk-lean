import CriticalFK.P491LevelRings

/-! Classification of the nonseam interfaces of a parent into its listed pieces and rings. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S48 S03 S08 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma level_loop_cover (hL : Level T ω L) (F : ChildFrames L) {n : ℕ}
    (H : Frame (L.x n).1) (i : S09.SourceLoop (capSample H.cap)) (hi : i ≠ capLoop H.cap) :
    (∃ (k : ℕ) (P : Piece (L.x n).1) (h : (L.pieces n)[k]? = some P) (hp : 0 < P.filling.1)
      (q : S09.SourceLoop (capSample (F n k P h hp).cap)), q ≠ capLoop (F n k P h hp).cap ∧
      childLoop P (explores_embedding (hL.2.1 n) (List.mem_of_getElem? h)) (F n k P h hp) H q = i) ∨
    ∃ r : LevelRing L n, r.loop hL H = i := by
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (fun h => hi ((capDecode_eq_none H i).mp h))
  let tr := levelTrack hL n
  obtain ⟨q',he⟩ := piece_loop_cast tr.start.symm (identity_embedding _) (tr.embedding
    (identity_embedding _) (Nat.zero_le _)) q
  have he : q = (tr.embedding (identity_embedding _) (Nat.zero_le _)).loopMap q' :=
    (identity_loopMap (L.x n).1 (identity_embedding _) q).symm.trans he
  have hcov := tr.cover (identity_embedding _) (fun P hp => explores_embedding (hL.2.1 n) hp)
    (Nat.zero_le _) q'
  rw [← he] at hcov
  rcases hcov with ⟨P,hP,q',he⟩ | ⟨k,s,r,hw,he⟩
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hP
    have hp := diskLoop_pos P.filling.2 q'
    let F' := F n k P hk hp
    let t := (capDecode F').symm (some q')
    refine .inl ⟨k,P,hk,hp,t,?_,?_⟩
    · change t ≠ capLoop F'.cap
      intro ht
      have ht' := congrArg (capDecode F') ht
      simp only [t,Equiv.apply_symm_apply,capDecode_seam] at ht'
      cases ht'
    · apply (capDecode H).injective
      rw [childLoop_decode]
      change (capDecode F' ((capDecode F').symm (some q'))).map _ = _
      rw [Equiv.apply_symm_apply,Option.map_some,he,hq]
  · let R : LevelRing L n := ⟨k,s,r,hw⟩
    refine .inr ⟨R,?_⟩
    apply (capDecode H).injective
    change capDecode H ((capDecode H).symm (some ((R.step hL).diskLoop (R.embedding hL)))) = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg some he).trans hq.symm

end CriticalFK.P491
