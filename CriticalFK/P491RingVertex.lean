import CriticalFK.P491TrackLoops
import CriticalFK.P491LoopCases

/-! A point of a central loop is within two flag diameters of its outer vertex. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P70 P84

def identity_embedding (D : S08.Filling) : DiskEmbedding D D id :=
  ⟨Function.injective_id, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩

section
variable {D E B X : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)
  {f : DiskDart B.2 → DiskDart X.2} (hf : DiskEmbedding B X f)
  (H : Frame X) (k : Fin w.length)

lemma centralFlag_origin (i : Fin w.length) :
    origin H.cap (f (e (.inr (i,true)))) =
      spot H.cap (centralFlag he hf H i true)
        (triangleCorner (Vertex.cr (centralFlag he hf H i true).2)) :=
  R.origin_eq (centralFlag_spec he hf H i true)

lemma ringSegment_vertex {ε : ℝ}
    (hsmall : ∀ i b p p', dist (H.place (spot H.cap (centralFlag he hf H i b) p))
      (H.place (spot H.cap (centralFlag he hf H i b) p')) < ε)
    (i : Fin w.length) (b : Bool) (s : unitInterval) :
    dist (H.place (ringSegment he hf H k ((i,b),s)).val)
      (H.place (origin H.cap (f (e (.inr (i,true)))))) < 2*ε := by
  have hmeet : ringSegment he hf H k ((i,b),(1 : unitInterval)) =
      ringSegment he hf H k ((i,true),(1 : unitInterval)) := by
    apply (ringSegment_coordinate he hf H k i i b true 1 1).mpr
    congr 1
    exact (ringParameter_eq b true 1 1).mpr (.inr ⟨rfl,rfl⟩)
  rw [centralFlag_origin he hf H]
  have h₁ := hsmall i b
    (segmentPoint (representative H.cap.sample.1).2 (centralFlag he hf H i b) s)
    (segmentPoint (representative H.cap.sample.1).2 (centralFlag he hf H i b) 1)
  have h₂ := hsmall i true
    (segmentPoint (representative H.cap.sample.1).2 (centralFlag he hf H i true) 1)
    (triangleCorner (Vertex.cr (centralFlag he hf H i true).2))
  change dist (H.place (ringSegment he hf H k ((i,b),s)).val)
    (H.place (ringSegment he hf H k ((i,b),1)).val) < ε at h₁
  change dist (H.place (ringSegment he hf H k ((i,true),1)).val) _ < ε at h₂
  rw [hmeet] at h₁
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma track_ring_flags_small (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c E (h : R.Track (L.x n).1 (wholePiece (L.x n).1)
      (L.split n) (L.word n) (L.pieces n) c E),
      ∀ i side runs (hw : (L.word n)[i]? = some (.face side runs)),
      ∀ k b p p',
        dist ((H n).place (spot (H n).cap
          (centralFlag (h.face hw).joined (h.embedding (identity_embedding _) (List.getElem?_eq_some_iff.mp hw).1.le) (H n) k b) p))
          ((H n).place (spot (H n).cap
          (centralFlag (h.face hw).joined (h.embedding (identity_embedding _) (List.getElem?_eq_some_iff.mp hw).1.le) (H n) k b) p')) < ε := by
  filter_upwards [central_flags_small hcap hL F H G hG hH hε] with n hn c E h i side runs hw k b p p'
  have hS := h.embedding (identity_embedding _) (List.getElem?_eq_some_iff.mp hw).1.le
  apply hn _ (h.face_avoids (identity_embedding _) hw) _ _ p p'
  rw [centralLoop_flag (h.face hw).joined hS (H n) (h.face hw).zero
    (centralFlag_spec (h.face hw).joined hS (H n) k b)]
  exact (capDecode (H n)).apply_symm_apply _

end CriticalFK.P491
