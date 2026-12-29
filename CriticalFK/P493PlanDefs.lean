import CriticalFK.P493NearOff
import CriticalFK.P493Diagonal
import CriticalFK.P493HoleFrame
import CriticalFK.P493MatchedIndices
import CriticalFK.P493OpenSubsequence
import CriticalFK.P493OpenAreaLimit
import CriticalFK.P493NumberBounds
import CriticalFK.P493SelectedHole
import CriticalFK.P493OutsideAssembly
import CriticalFK.P493UniformCouplings
import CriticalFK.P493KernelCover
import CriticalFK.P191AreaMarks
import CriticalFK.S09StatementsMass

/-! Contracts shared by the independent parts of the P493 plan.
No contract below is asserted as a theorem. In particular, retaining resolved
children is a construction obligation, not a property of every valid open step. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

def planHole {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (j : ℕ) : Set ℂ :=
  T.map ω j '' Metric.closedBall 0 1

def planResolvedKids {Ω : Type} [MeasurableSpace Ω]
    (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (j : ℕ) : Prop :=
  ∀ i, (T.piece ω i).isSome → i ≠ j → ∀ ε > 0, ∀ᶠ n in atTop,
    FullNear T 0 ε (L.child i n) (T.shift i ω)

def planResolved {Ω : Type} [MeasurableSpace Ω] (O : OpenStep Ω)
    (T : TreeSpace Ω) (pick : S07.CornerPath → Option ℕ) : Prop :=
  ∀ᵐ z ∂O.law.prod T.law, ∀ C : ℕ → FDisk,
    (∀ n, (C n).1.1 = O.per n z.1) →
    ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C n)) ∧
      Level T (O.tree z.1 z.2) L ∧ LateSmall T (O.tree z.1 z.2) L ∧
      ∀ j, (T.piece (O.tree z.1 z.2) j).isSome →
        if pick (T.path (O.tree z.1 z.2)) = some j then
          T.shift j (O.tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
        else ∀ ε > 0, ∀ᶠ n in atTop,
          FullNear T 0 ε (L.child j n) (T.shift j (O.tree z.1 z.2))

def PlanOpenConstruction : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (T : TreeSpace Ω), IsDiskTree T →
    ∀ pick : S07.CornerPath → Option ℕ, Measurable pick →
      (∀ᵐ v ∂S07.uniformSplitLaw 1, ∀ j, pick v = some j →
        (S07.jumpEnumeration v j).isSome) →
      ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∃ r : ℕ → ℕ, StrictMono r ∧
        ∃ O : OpenStep Ω, O.Valid T 0 pick (k ∘ r) ∧
          O.Exterior T pick (k ∘ r) ∧ planResolved O T pick

def planChildControl {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω)
    (ω : Ω) (L : LevelData) (j : ℕ) (F : ChildFrames L) : Prop :=
  KidsNear T ω L F (fun i => if i = j then {Metric.closedBall 0 1} else ∅) ∧
  ∀ i, (T.piece ω i).isSome → i ≠ j →
    (Tendsto (fun n => finiteArea (L.child i n)) atTop
      (𝓝 (T.disk (T.shift i ω)).totalArea)) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ P
      (h : (L.pieces n)[L.step i n]? = some P) (hp : 0 < P.filling.1),
      AreaNear ε ∅ (F n _ P h hp) (T.disk (T.shift i ω))

def PlanChildSelection : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω)
    (L : LevelData) (j : ℕ), Level T ω L → (T.piece ω j).isSome →
    planResolvedKids T ω L j →
    Tendsto (fun n => relativePinch (L.child j n).1) atTop (𝓝 0) →
    ∃ F : ChildFrames L, planChildControl T ω L j F

/-- The full flags belonging to the crossed darts of a piece, in parent units.
The factor is one half of areaUnit: there are two flags per Tutte triangle. -/
def planCore {D : S08.Filling} (H : Frame D) (P : Piece D) : Measure ST3.Sphere :=
  ENNReal.ofReal (areaUnit D.1 / 2) •
    ∑ t : ST1.Flag (ST4.size H.cap.index),
      if ∃ a, H.cap.darts (.inl t) = .inl (.inl (P.dart a)) then
        ST1.triangleArea.map (fun p => H.place (spot H.cap t p)) else 0

def planCoreAt {D : S08.Filling} (H : Frame D) (l : List (Piece D))
    (i : ℕ) : Measure ST3.Sphere :=
  (l[i]?).elim 0 (planCore H)

def PlanCoreAccounting : Prop :=
  (∀ (D : S08.Filling) (H : Frame D),
    planCore H (wholePiece D) ≤ H.area ∧
    planCore H (wholePiece D) univ = ENNReal.ofReal (S03.diskVolume D.2 * areaUnit D.1) ∧
    H.area univ ≤ ENNReal.ofReal ((S03.diskVolume D.2 + D.1 : ℕ) * areaUnit D.1)) ∧
  ∀ (x : FDisk) (b : S08.SideLengths) (w : List F14.Step) (l : List (Piece x.1)),
    Explores x b w l → ∀ H : Frame x.1,
      (∀ I : Finset ℕ, (∑ i ∈ I, planCoreAt H l i) ≤ H.area) ∧
      ∀ i P, l[i]? = some P →
        planCoreAt H l i univ = ENNReal.ofReal (S03.diskVolume P.filling.2 * areaUnit x.1.1)

def planPieceArea {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω)
    (i : ℕ) : Measure ST3.Sphere :=
  ENNReal.ofReal (S07.jumpSize (T.path ω) i ^ 2) •
    (T.disk (T.shift i ω)).area.map (fun z => OnePoint.some (T.map ω i z))

def PlanChildTransport : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω)
    (L : LevelData) (j : ℕ), Level T ω L →
    ∀ (F : ChildFrames L), planChildControl T ω L j F →
    ∀ H : ∀ n, Frame (L.x n).1,
      ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)) →
      ∀ i, (T.piece ω i).isSome → i ≠ j →
        S09.FiniteWeakly (fun n => planCoreAt (H n) (L.pieces n) (L.step i n))
          (planPieceArea T ω i)

def planExteriorArea {Ω : Type} [MeasurableSpace Ω]
    (T : TreeSpace Ω) (ω : Ω) (j : ℕ) : ℝ :=
  (T.disk ω).totalArea - S07.jumpSize (T.path ω) j ^ 2 * (T.disk (T.shift j ω)).totalArea

def planExteriorConverges {Ω : Type} [MeasurableSpace Ω]
    (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (j : ℕ) : Prop :=
  Tendsto (fun n => ((S03.diskVolume (L.x n).1.2 : ℝ) -
    S03.diskVolume (L.child j n).1.2) * areaUnit (L.size n))
    atTop (𝓝 (planExteriorArea T ω j))

def PlanExteriorTransfer : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω)
    (L : LevelData) (j : ℕ), Level T ω L → (T.piece ω j).isSome →
    ∀ (F : ChildFrames L), planChildControl T ω L j F →
    ∀ H : ∀ n, Frame (L.x n).1,
      ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)) →
      planExteriorConverges T ω L j →
      ∀ ε > 0, ∀ᶠ n in atTop,
        AreaNear ε (planHole T ω j) (H n) (T.disk ω) ∧
        AreaBack ε (planHole T ω j) (H n) (T.disk ω)

def PlanDeterministicNear : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω)
    (L : LevelData) (j : ℕ), Level T ω L → Consistent T ω L →
    LateSmall T ω L → (T.piece ω j).isSome → planResolvedKids T ω L j →
    Tendsto (fun n => relativePinch (L.child j n).1) atTop (𝓝 0) →
    planExteriorConverges T ω L j →
    ∀ ε > 0, ∀ᶠ n in atTop, NearOff ε (planHole T ω j) (L.x n).1 (T.disk ω)

/-- The tape belongs to the outside so that the variable filling is countable. -/
def planBad {Ω : Type} [MeasurableSpace Ω] (O : OpenStep Ω) (T : TreeSpace Ω)
    (pick : S07.CornerPath → Option ℕ) (ε : ℝ) (n : ℕ) (C : S08.Filling) :
    Set ((O.Out × Tape) × Ω) :=
  {z | C.1 = O.per n z.1.1 ∧ ¬ NearOff ε
    (planHole T (O.tree z.1.1 z.2) ((pick (T.path (O.tree z.1.1 z.2))).getD 0))
    (O.fill n z.1.1 (C, z.1.2)).1 (T.disk (O.tree z.1.1 z.2))}

def PlanUniformNear : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (T : TreeSpace Ω), IsDiskTree T → ∀ (O : OpenStep Ω)
    (pick : S07.CornerPath → Option ℕ) (k : ℕ → ℕ),
    O.Valid T 0 pick k → O.Exterior T pick k → planResolved O T pick →
    Measurable pick → Tendsto k atTop atTop →
    (∀ᵐ ω ∂T.law, ∃ j, pick (T.path ω) = some j ∧
      (T.piece ω j).isSome ∧ 0 < S07.jumpSize (T.path ω) j) →
    ∀ N : ℕ → O.Out → ℕ, (∀ n, Measurable (N n)) →
    (∀ᵐ o ∂O.law, ∀ n C, C.1.1 = O.per n o →
      S03.diskVolume (O.fill n o C).1.2 = N n o + S03.diskVolume C.1.2) →
    (∀ᵐ z ∂O.law.prod T.law,
      Tendsto (fun n => (N n z.1 : ℝ) * areaUnit (k n)) atTop
        (𝓝 (planExteriorArea T (O.tree z.1 z.2)
          ((pick (T.path (O.tree z.1 z.2))).getD 0)))) →
    ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ n in atTop,
      ∀ Q : Measure ((((O.Out × Tape) × Ω) × S08.Filling)), IsProbabilityMeasure Q →
        Q.map Prod.fst = (O.law.prod tapeLaw).prod T.law →
        Q.map (fun z => (z.1.1, z.2)) =
          filled (O.law.prod tapeLaw) (fun z => O.per n z.1) →
        Q (kernelBad (planBad O T pick ε n)) ≤ η

end CriticalFK.P493
