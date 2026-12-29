import CriticalFK.P491TrackCover
import CriticalFK.P491RingNumbers
import CriticalFK.P491RingPosition

/-! Canonical central loops and their frontier coordinates in a level. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S03 S08 S48 F14 I01 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

def levelLengths (hL : Level T ω L) (n : ℕ) : ℕ → SideLengths :=
  (R.exists_track (hL.2.1 n).2.2.1).choose

def levelSurvivor (hL : Level T ω L) (n : ℕ) : ℕ → Piece (L.x n).1 :=
  (R.exists_track (hL.2.1 n).2.2.1).choose_spec.choose

lemma levelTrack (hL : Level T ω L) (n : ℕ) :
    R.Track (L.x n).1 (wholePiece (L.x n).1) (L.split n) (L.word n) (L.pieces n)
      (levelLengths hL n) (levelSurvivor hL n) :=
  (R.exists_track (hL.2.1 n).2.2.1).choose_spec.choose_spec

structure LevelRing (L : LevelData) (n : ℕ) where
  index : ℕ
  side : Side
  runs : List ℕ
  word : (L.word n)[index]? = some (.face side runs)

namespace LevelRing
variable {n : ℕ} (hL : Level T ω L) (r : LevelRing L n)

lemma index_lt : r.index < (L.word n).length := (List.getElem?_eq_some_iff.mp r.word).1

def step : FaceStep (levelSurvivor hL n r.index) (levelSurvivor hL n (r.index+1))
    (levelLengths hL n r.index) (levelLengths hL n (r.index+1)) r.side r.runs :=
  (levelTrack hL n).face r.word

lemma embedding : DiskEmbedding (levelSurvivor hL n r.index).filling (L.x n).1
    (levelSurvivor hL n r.index).dart :=
  (levelTrack hL n).embedding (identity_embedding _) r.index_lt.le

def loop (H : Frame (L.x n).1) : S09.SourceLoop (capSample H.cap) :=
  centralLoop (r.step hL).joined (r.embedding hL) H (r.step hL).zero

def tour (H : Frame (L.x n).1) : ParametrizedLoop :=
  centralTour (r.step hL).joined (r.embedding hL) H (r.step hL).zero

lemma tour_loop (H : Frame (L.x n).1) : loopOf (r.tour hL H) = loopOf (H.tour (r.loop hL H)) :=
  centralTour_loop _ _ _ _

def segment (H : Frame (L.x n).1) (k : Fin (runWord r.side r.runs).length) (b : Bool) (s : unitInterval) : Sphere :=
  H.place (ringSegment (r.step hL).joined (r.embedding hL) H (r.step hL).zero ((k,b),s)).val

lemma tour_segment (H : Frame (L.x n).1) (k : Fin (runWord r.side r.runs).length) (b : Bool) (s : unitInterval) :
    r.tour hL H (((k.val : ℝ) + (ringParameter b s).val) / (runWord r.side r.runs).length : ℝ) =
      r.segment hL H k b s := by
  change H.place (centralCircle _ _ _ _ _).val = _
  rw [centralCircle_segment]
  rfl

include hL in
lemma tour_surjective (H : Frame (L.x n).1) (t : LoopCircle) :
    ∃ (k : Fin (runWord r.side r.runs).length) (b : Bool) (s : unitInterval),
      (((k.val : ℝ) + (ringParameter b s).val) / (runWord r.side r.runs).length : ℝ) = t := by
  obtain ⟨⟨⟨k,b⟩,s⟩,hs⟩ := ringSegment_surjective (r.step hL).joined (r.embedding hL) H
    (r.step hL).zero (centralCircle (r.step hL).joined (r.embedding hL) H (r.step hL).zero t)
  exact ⟨k,b,s,(centralCircle (r.step hL).joined (r.embedding hL) H (r.step hL).zero).injective
    ((centralCircle_segment _ _ _ _ k b s).trans hs)⟩

def occurrence (k : Fin (runWord r.side r.runs).length) : F14.Occurrence :=
  R.outOcc (levelLengths hL n r.index) r.runs.length
    (R.ct (runWord r.side r.runs) true (k.val+1)-1) r.side

def dart (H : Frame (L.x n).1) (k : Fin (runWord r.side r.runs).length) : DiskDart (L.x n).1.2 :=
  ((levelTrack hL n).face_occ r.word H.cap H.exact k).choose

lemma dart_occ (H : Frame (L.x n).1) (k : Fin (runWord r.side r.runs).length) :
    OccAt (L.x n) (L.split n) (L.word n) (r.index+1) (r.occurrence hL k) (r.dart hL H k) :=
  ((levelTrack hL n).face_occ r.word H.cap H.exact k).choose_spec.1

lemma dart_origin (H : Frame (L.x n).1) (k : Fin (runWord r.side r.runs).length) :
    origin H.cap ((levelSurvivor hL n r.index).dart ((r.step hL).equiv (.inr (k,true)))) =
      origin H.cap (r.dart hL H k) :=
  ((levelTrack hL n).face_occ r.word H.cap H.exact k).choose_spec.2

include hL in
lemma counts (k : Fin (runWord r.side r.runs).length) :
    1 ≤ R.ct (runWord r.side r.runs) true (k.val+1) ∧
    R.ct (runWord r.side r.runs) true (k.val+1) ≤ r.runs.length ∧
    R.ct (runWord r.side r.runs) false (k.val+1) ≤ r.runs.sum := by
  let A := r.step hL
  have hp : 2 ≤ (levelSurvivor hL n r.index).filling.1 := by
    rw [A.per]; unfold SideLengths.perimeter; omega
  have H := R.run_RW A.child.filling.2 A.outer.2 r.side A.positive A.childPer (by
    have := A.outerPer; omega)
  exact ⟨H.ct_pos (Nat.succ_pos _), (R.ct_mono _ _ k.isLt).trans_eq (R.run_true _ _),
    (R.ct_mono _ _ k.isLt).trans_eq (R.run_false _ _)⟩

lemma nonseam (H : Frame (L.x n).1) : r.loop hL H ≠ capLoop H.cap :=
  centralLoop_ne_seam _ _ _ _

lemma same_index {r' : LevelRing L n} (h : r.index = r'.index) : r = r' := by
  obtain ⟨i,s,l,hw⟩ := r
  obtain ⟨i',s',l',hw'⟩ := r'
  dsimp only at h
  subst i'
  obtain ⟨rfl,rfl⟩ := F14.Step.face.inj (Option.some.inj (hw.symm.trans hw'))
  rfl

end LevelRing

lemma level_ring_segment_small (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (r : LevelRing L n) k b s,
      dist (r.segment hL (H n) k b s) ((H n).place (origin (H n).cap (r.dart hL (H n) k))) < ε := by
  filter_upwards [track_ring_flags_small hcap hL F H G hG hH (show 0 < ε/2 by positivity)] with n hn r k b s
  have hh := ringSegment_vertex (r.step hL).joined (r.embedding hL) (H n) (r.step hL).zero
    (hn _ _ (levelTrack hL n) _ _ _ r.word) k b s
  rw [r.dart_origin] at hh
  exact hh.trans_le (by linarith)

end CriticalFK.P491
