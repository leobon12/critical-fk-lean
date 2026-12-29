import CriticalFK.S48DefsFinite
import CriticalFK.S48DefsLimit
import CriticalFK.P191Couple

/-! S48: nearness of a finite disk and the critical disk of length 1. A frame places the capped disk on the
sphere: the closed side of the disk goes onto the closed unit disc, so the boundary of the disk itself
need not be simple. Nothing is claimed inside of the sets of the family `𝒦`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- The closed unit disc on the sphere. -/
def closedDisc : Set ST3.Sphere := OnePoint.some '' Metric.closedBall (0 : ℂ) 1

/-- A placement of a capped disk with a parametrization of every loop. No orientation is asserted here;
it follows from the order of the slots (`BoundaryOrientation`). -/
structure Frame (D : S08.Filling) where
  cap : I01.JoinedDisk D.1 D.2
  exact : cap.Exact
  place : Cap cap ≃ₜ ST3.Sphere
  tour : S09.SourceLoop (capSample cap) → ST3.ParametrizedLoop
  tour_spec : ∀ i, Function.Injective (tour i) ∧ range (tour i) = place ''
    ST1.interfaceTrace (ST1.representative cap.sample.1).1.val (ST1.representative cap.sample.1).2 i
  seam : place '' ST1.interfaceTrace (ST1.representative cap.sample.1).1.val
    (ST1.representative cap.sample.1).2 (capLoop cap) = OnePoint.some '' Metric.sphere (0 : ℂ) 1
  outer : place (redPoint cap) = OnePoint.infty

variable {D : S08.Filling}

/-- The part of the ring at the link number `i` which lies in the closed side is within `ε` of the boundary
label `i/k`. (The flags at the links cover the whole ring, so this needs `k` large.) -/
def BoundaryNear (ε : ℝ) (F : Frame D) (y : LoopDisk) : Prop :=
  ∀ i s t, ringFlag F.cap i s = some t → ∀ p, F.place (spot F.cap t p) ∈ closedDisc →
    dist (F.place (spot F.cap t p)) (OnePoint.some (y.label (i / D.1))) < ε

/-- `S` lies within `ε` of one of the sets of the family. -/
def InsideOne (ε : ℝ) (𝒦 : Set (Set ℂ)) (S : Set ST3.Sphere) : Prop :=
  ∃ K ∈ 𝒦, ∀ z ∈ S, ∃ u ∈ K, dist z (OnePoint.some u) < ε

/-- All flags of the closed side are small, or inside of an unresolved set. -/
def FlagsNear (ε : ℝ) (𝒦 : Set (Set ℂ)) (F : Frame D) : Prop :=
  ∀ t, (∀ p q, F.place (spot F.cap t p) ∈ closedDisc → F.place (spot F.cap t q) ∈ closedDisc →
      dist (F.place (spot F.cap t p)) (F.place (spot F.cap t q)) < ε) ∨
    InsideOne ε 𝒦 (range (fun p => F.place (spot F.cap t p)) ∩ closedDisc)

/-- Partial matching of all loops except the seam, with both perimeters in units of the disk; unmatched loops of
both sides are small or inside of an unresolved set. -/
def LoopsNear (ε : ℝ) (𝒦 : Set (Set ℂ)) (F : Frame D) (y : LoopDisk) : Prop :=
  ∃ (A : Set (S09.SourceLoop (capSample F.cap))) (B : Set (ST3.Occurrence y.2)) (e : A ≃ B),
    capLoop F.cap ∉ A ∧
    (∀ i : A, ST3.dLoop (ST3.loopOf (F.tour i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
        cutLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
        cutLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ∉ A → i ≠ capLoop F.cap →
      (ST3.loopOf (F.tour i)).diameter < ε ∨ InsideOne ε 𝒦 (range (F.tour i))) ∧
    ∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter < ε ∨ InsideOne ε 𝒦 (ST3.occurrenceLoop j).trace

def SpatialNear (ε : ℝ) (𝒦 : Set (Set ℂ)) (F : Frame D) (y : LoopDisk) : Prop :=
  BoundaryNear ε F y ∧ FlagsNear ε 𝒦 F ∧ LoopsNear ε 𝒦 F y

/-- The area of the closed side in the unit of the disk; the half ring is included (negligible, `k / k²`). -/
def Frame.area (F : Frame D) : Measure ST3.Sphere :=
  (ENNReal.ofReal (2 * ((capSample F.cap).1 : ℕ) * areaUnit D.1) •
    S09.placedArea (capSample F.cap) F.place).restrict closedDisc

/-- One-sided closeness of the areas off the `ε`-neighbourhood of `R`. With `R = ∅` and near total masses
(`TreeNear`) this is weak closeness. -/
def AreaNear (ε : ℝ) (R : Set ℂ) (F : Frame D) (y : LoopDisk) : Prop :=
  ∀ S : Set ST3.Sphere, IsClosed S →
    F.area (S \ Metric.thickening ε (OnePoint.some '' R)) ≤
      (y.area.map OnePoint.some) (Metric.thickening ε S) + ENNReal.ofReal ε

/-! Observations of the exploration. -/

/-- The scaled length path of a word is near the limit path after a change of time, up to a time where the
side sum is below `ε`. -/
def PathNear (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (v : S07.CornerPath) : Prop :=
  ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ S07.perimeter v h < ε ∧
    ∃ l : ℝ≥0 ≃o ℝ≥0, ∀ t ≤ h, |(l t : ℝ) - t| < ε ∧
      dist (S08.vectorEval (S08.sequencePath k b (asSequence w)) (l t)) (v.2.val t) < ε

/-- The step `i` of the word matches the jump at `(t, a)`. -/
def JumpNear (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (i : ℕ)
    (v : S07.CornerPath) (t : ℝ≥0) (a : S07.Side) : Prop :=
  ∃ (s : F14.Step) (c : S08.SideLengths), w[i]? = some s ∧
    S08.beforeLengths b (asSequence w) i = some c ∧ S08.continuumSide s.side = a ∧
    SignType.sign (s.increment : ℝ) = SignType.sign (S07.sideJump v a t) ∧
    |S08.stepTime k i - t| < ε ∧ |(s.increment : ℝ) / k - S07.sideJump v a t| < ε ∧
    abs ((s.child : ℝ) / k - abs (S07.sideJump v a t)) < ε ∧
    |(c.get s.side : ℝ) / k - S07.sideLeft v a t| < ε ∧
    match s with | .bridge _ _ => True | .face _ runs => ¬ S08.RingDiscrepancy runs ε

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Explorations near to depth `d`**, in the chart of the root. `cell` gives the places of the darts of the current
disk, `view` maps its limit disk into the root. At every node: near areas in the unit of that disk, and the
whole finite cell near the whole limit cell; above depth `d`: split, path, an injection `m` of the
jumps of size at least `ε` into the steps, and all other pieces small. The perimeter of a matched piece is near the
recorded perimeter of its component (P491: the record of a component does not read the length path, so without this
clause a larger `ε` would not be weaker). -/
def TreeNear (T : TreeSpace Ω) (ε : ℝ) : ℕ → (x : FDisk) → (S03.DiskDart x.1.2 → Set ST3.Sphere) →
    Ω → (ℂ → ℂ) → Prop
  | 0, x, cell, ω, view => |finiteArea x - (T.disk ω).totalArea| < ε ∧
      ∀ a, ∀ z ∈ cell a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (view u)) < ε
  | d + 1, x, cell, ω, view => (|finiteArea x - (T.disk ω).totalArea| < ε ∧
      ∀ a, ∀ z ∈ cell a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (view u)) < ε) ∧
      ∃ b w l, Explores x b w l ∧ PathNear ε x.1.1 b w (T.path ω) ∧
        ∃ m : {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter} → ℕ, Function.Injective m ∧
          (∀ n c, T.piece ω n.val = some c → ∃ a, S07.toBool a = c.side ∧
            JumpNear ε x.1.1 b w (m n) (T.path ω) c.time a) ∧
          (∀ i p, l[i]? = some p → (∀ n, m n ≠ i) → (p.filling.1 : ℝ) / x.1.1 < 2 * ε) ∧
          ∀ n, ∃ (p : Piece x.1) (_ : l[m n]? = some p),
            (∀ c, T.piece ω n.val = some c → |(p.filling.1 : ℝ) / x.1.1 - c.perimeter| < ε) ∧
            TreeNear T ε d (p.filling, childTape x.2 (m n)) (fun a => cell (p.dart a))
              (T.shift n.val ω) (view ∘ T.map ω n.val)

/-- **Nearness to depth `d`**: one frame for space, loops and explorations; unresolved are the cells of
generation `d`. -/
def Near (T : TreeSpace Ω) (d : ℕ) (ε : ℝ) (x : FDisk) (ω : Ω) : Prop :=
  ∃ F : Frame x.1, SpatialNear ε (cells T d ω) F (T.disk ω) ∧
    TreeNear T ε d x (fun a => F.place '' dartCell F.cap a) ω id

/-- Nearness to depth `d` with everything resolved, in the SAME frame. This is the form for the users. -/
def FullNear (T : TreeSpace Ω) (d : ℕ) (ε : ℝ) (x : FDisk) (ω : Ω) : Prop :=
  ∃ F : Frame x.1, SpatialNear ε ∅ F (T.disk ω) ∧ AreaNear ε ∅ F (T.disk ω) ∧
    TreeNear T ε d x (fun a => F.place '' dartCell F.cap a) ω id

/-- The claim of the induction: for all large perimeters the laws have a coupling near to depth `d`. -/
def Coupled (T : TreeSpace Ω) (d : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in atTop, P191.CoupledUpTo ε (finiteLaw k) T.law (Near T d ε)

theorem InsideOne.empty {ε : ℝ} {S : Set ST3.Sphere} : ¬ InsideOne ε ∅ S := fun ⟨_, h, _⟩ => h
example (F : Frame D) (S : Set ST3.Sphere) :
    F.area S ≤ ENNReal.ofReal (2 * ((capSample F.cap).1 : ℕ) * areaUnit D.1) *
      S09.placedArea (capSample F.cap) F.place S :=
  (Measure.restrict_apply_le _ _).trans_eq (by simp)

end CriticalFK.S48
