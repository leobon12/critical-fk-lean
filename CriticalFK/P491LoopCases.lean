import CriticalFK.P491RunDisjoint
import CriticalFK.P491SameFlags

/-! The exhaustive parent-loop classification, including zero-perimeter pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P84

lemma diskDart_pos {p : ℕ} (D : Disk p) (a : DiskDart D) : 0 < p := by
  cases D with
  | inl _ => exact Fin.elim0 a
  | inr T => exact T.2.property.1

lemma diskLoop_pos {p : ℕ} (D : Disk p) (i : DiskLoops D) : 0 < p := by
  induction i using Quot.inductionOn with | h a => exact diskDart_pos D a.val

lemma identity_loopMap (D : S08.Filling)
    (h : DiskEmbedding D D id) (i : DiskLoops D.2) : h.loopMap i = i := by
  induction i using Quot.inductionOn with | h a => rfl

lemma explores_loop_cases {x : FDisk} {b w l} (hx : Explores x b w l)
    (H : Frame x.1) (i : S09.SourceLoop (capSample H.cap)) (hi : i ≠ capLoop H.cap) :
    (∃ (P : Piece x.1) (hP : P ∈ l) (q : DiskLoops P.filling.2),
      capDecode H i = some ((explores_embedding hx hP).loopMap q)) ∨
    ∃ (k : ℕ) (P : Piece x.1) (s : F14.Side) (runs : List ℕ) (q : DiskLoops x.1.2),
      l[k]? = some P ∧ w[k]? = some (.face s runs) ∧ capDecode H i = some q ∧
      FaceLoopAt x.1 P s runs q ∧ LoopAvoids q l := by
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (fun h => hi ((capDecode_eq_none H i).mp h))
  let hId : DiskEmbedding x.1 x.1 id :=
    ⟨Function.injective_id,fun _ => rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩
  have h := run_loop_cases_avoids hx.2.2.1 hId q
  rcases h with ⟨P,hP,j,hj⟩ | ⟨k,P,s,runs,hP,hw,hF,hV⟩
  · have hj' : (explores_embedding hx hP).loopMap j = q :=
      hj.trans (identity_loopMap x.1 hId q)
    exact Or.inl ⟨P,hP,j,hq.trans (congrArg some hj'.symm)⟩
  · have hid := identity_loopMap x.1 hId q
    exact Or.inr ⟨k,P,s,runs,q,hP,hw,hq,hid ▸ hF,hid ▸ hV⟩

lemma loopAvoids_flag {D : S08.Filling} (H : Frame D) {q : DiskLoops D.2}
    {l : List (Piece D)} (hV : LoopAvoids q l)
    {t' : Flag (ST4.size H.cap.index)}
    (ht : capDecode H (comp (representative H.cap.sample.1) t') = some q)
    {P : Piece D} (hP : P ∈ l) (F : Frame P.filling)
    (t : Flag (ST4.size F.cap.index)) : ¬ SameFlag H.cap P F.cap t t' := by
  rintro ⟨a,_,ha⟩
  have hc : diskCrossed D.2 (P.dart a) := by
    have h := (H.exact.2.2.2.1 (.inl t')).mp ⟨t',rfl⟩
    rwa [ha] at h
  rw [capDecode_inner H t' (P.dart a) hc ha] at ht
  exact hV _ hc (Option.some.inj ht) P hP a rfl

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

/-- All flags of central loops shrink uniformly, since they avoid every listed piece. -/
lemma central_flags_small (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : DiskLoops (L.x n).1.2), LoopAvoids q (L.pieces n) →
      ∀ (t : Flag (ST4.size (H n).cap.index)),
        capDecode (H n) (comp (representative (H n).cap.sample.1) t) = some q →
        ∀ p p', dist ((H n).place (spot (H n).cap t p))
          ((H n).place (spot (H n).cap t p')) < ε := by
  obtain ⟨δ,hδ,hd⟩ := uniform_some (show 0 < ε/3 by positivity)
  filter_upwards [hG.2.2.2.1 δ hδ,hH (ε/3) (by positivity)] with n hn hnH q hV t ht p p'
  have hne : comp (representative (H n).cap.sample.1) t ≠ capLoop (H n).cap := by
    intro he
    rw [he,capDecode_seam] at ht
    cases ht
  obtain ⟨a,_,ha⟩ := flag_inner (H n) hne
  have hs : ∀ p, spot (H n).cap t p ∈ capSide (H n).cap := fun p =>
    ((hcap _ (size_pos hL n)).2 (H n).cap (H n).exact).2.1 a (flag_cell _ ha p)
  rcases hn t with hsmall | ⟨j,hj,P,hP,hp,t',hmatch⟩
  · have hh := hd _ ((hG.1 n).2 (hs p)) _ ((hG.1 n).2 (hs p')) (hsmall p p' (hs p) (hs p'))
    have hb := hnH _ (hs p')
    rw [dist_comm] at hb
    have htri := dist_triangle4 ((H n).place (spot (H n).cap t p))
      (OnePoint.some (G n (spot (H n).cap t p)))
      (OnePoint.some (G n (spot (H n).cap t p'))) ((H n).place (spot (H n).cap t p'))
    linarith [hnH _ (hs p)]
  · exact (loopAvoids_flag (H n) hV ht (List.mem_of_getElem? hP) (F n _ P hP hp) t' hmatch).elim

end CriticalFK.P491
