import CriticalFK.S48DefsLevel

/-! S48, deterministic statements about ONE level. There is no
probability here: one sample `ω` and one sequence of finite disks. The families `𝒦 j` of unresolved sets of
the pieces are arbitrary; with `𝒦 j = {closed disc}` nothing is known inside of the piece `j`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

variable {Ω : Type} [MeasurableSpace Ω]

/-- The pieces of all jumps are near, relative to the families `𝒦 j`. -/
def KidsNear (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) : Prop :=
  (∀ j, ∀ K ∈ 𝒦 j, K ⊆ Metric.closedBall 0 1) ∧
  ∀ j, (T.piece ω j).isSome → ∀ ε > 0, ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
    SpatialNear ε (𝒦 j) (F n _ P h hp) (T.disk (T.shift j ω))

/-- The frames `H` of the parents are uniformly near the maps `G` on the closed sides. -/
def FramesFollow {D : ℕ → S08.Filling} (H : ∀ n, Frame (D n)) (G : ∀ n, Cap (H n).cap → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ capSide (H n).cap, dist ((H n).place u) (OnePoint.some (G n u)) < ε

/-- **S1, pp. 75–80.** Comparison maps exist: limit labels at the frontiers, closure map after frame on the pieces of
the jumps, one point on every other piece, interpolation on the ring triangles. Two occurrences of one
vertex get near labels by `Consistent`; the ends of an edge have near heights or are the two tips.
from: S09.D5_B, S09.U5_B_transmission, CapSphere, S08.L5_10a (heights of the pieces). -/
def LevelMap : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L → Consistent T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2, (∀ n, (J n).Exact) → ∃ G, IsLevelMap T ω L J F G

/-- **S2, pp. 78, 80, 81, (5.2), (5.3).** The comparison maps have uniform lifts and dense images. Points in the open
disc of a piece are joined there; all others are joined along frontiers through a FINITE chain of
contacts (`S07.ExactContacts` in `StepGeometry`): a link of height `h` through one vertex slightly
below, copies of a trunk time through consecutive active edges, the target through the survivor.
from: S09.D5_B, S09.C5_13 (only as orientation), S09.LiftEquivalence (sequences), CapSphere. -/
def LevelLifts : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2, (∀ n, (J n).Exact) →
        ∀ G, IsLevelMap T ω L J F G → SideLifts J G

/-- **S3, p. 78, Lemma 5.15 for the closed side.** Continuous maps of the closed sides into the closed disc with
uniform lifts, dense images and the boundary labels of `y` in the limit are uniformly near frames. No
exploration occurs. The outside is glued radially, then the seam is corrected near the circle.
from: S09.L5_15 (F06), CapSphere, P191Seam.exists_correction. -/
def NearHomeomorphism : Prop :=
  ∀ (D : ℕ → S08.Filling) (J : ∀ n, I01.JoinedDisk (D n).1 (D n).2) (y : LoopDisk), RegularDisk y →
    Tendsto (fun n => (D n).1) atTop atTop → (∀ n, 0 < (D n).1) → (∀ n, (J n).Exact) →
    ∀ G : ∀ n, Cap (J n) → ℂ,
      (∀ n, ContinuousOn (G n) (capSide (J n)) ∧ MapsTo (G n) (capSide (J n)) (Metric.closedBall 0 1)) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ i s t, ringFlag (J n) i s = some t → ∀ p, spot (J n) t p ∈ capSide (J n) →
        dist (G n (spot (J n) t p)) (y.label (i / (D n).1)) < ε) →
      SideLifts J G →
      ∃ (H : ∀ n, Frame (D n)) (hH : ∀ n, (H n).cap = J n), FramesFollow H fun n => hH n ▸ G n

/-- **S4a, pp. 80, 81.** Frames which follow comparison maps are near for boundary, flags and all loops with both
perimeters; unresolved are the images of the unresolved sets of the pieces. The loops of the parent
are the central loops of the ring steps and the loops of the pieces.
from: F1a's incidences, S09.RingTourRecognition (P263, method), LoopsSplit in `StepGeometry`. -/
def LevelNear : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ),
        IsLevelMap T ω L (fun n => (H n).cap) F G → FramesFollow H G →
        (∀ ε > 0, ∀ᶠ n in atTop, SpatialNear ε (liftFamily T ω 𝒦) (H n) (T.disk ω)) ∧
        ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u))

/-- **S4b, pp. 73, 79.** The observations pass from the pieces to the parent, one generation deeper, in the chart of
the parent. The hypothesis on the late pieces is `TailSmall` along the sequence.
from: uniform continuity of the closure maps, `Level`. -/
def LevelTree : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    LateSmall T ω L →
    ∀ (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1),
      ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)) →
      Tendsto (fun n => finiteArea (L.x n)) atTop (𝓝 (T.disk ω).totalArea) →
      ∀ d, (∀ j, (T.piece ω j).isSome → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
          TreeNear T ε d (P.filling, childTape (L.x n).2 (L.step j n))
            (fun a => (F n _ P h hp).place '' dartCell (F n _ P h hp).cap a) (T.shift j ω) id) →
      ∀ ε > 0, ∀ᶠ n in atTop,
        TreeNear T ε (d + 1) (L.x n) (fun a => (H n).place '' dartCell (H n).cap a) ω id

end CriticalFK.S48
