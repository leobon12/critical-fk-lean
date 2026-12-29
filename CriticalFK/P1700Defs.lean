import CriticalFK.P1637Tree
import CriticalFK.P144OccurrenceTopology

/-! P1700: definitions for `P1637.Gap3` (`CellsAgree`). A picture is a closed disc which is cut into cells at all addresses. A code is what
the tree knows of it. Two pictures which follow the same code differ by a homeomorphism (`SoftPictures`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal CriticalFK.P144
namespace CriticalFK.P1700
open S07 S48

/-- Points of the skeleton of the cell at `a` (named by the occurrences `O a`) and the chart of its child number `i`, each in the unit disc
of its own cell. -/
structure Picture (O : List ℕ → Type) where
  o : ∀ a, O a → ℂ
  m : List ℕ → ℕ → ℂ → ℂ

/-- Chart of the cell `b ++ a` in the cell `b`. -/
def Picture.view {O : List ℕ → Type} (P : Picture O) : List ℕ → List ℕ → ℂ → ℂ
  | _, [] => id
  | b, i :: a => P.m b i ∘ P.view (b ++ [i]) a

/-- What the tree knows: which occurrences are the same point; the occurrence at the label `t` of the outer circle; the occurrence of the
parent at the label `t` of the outer circle of the child `i`. -/
structure Code (O : List ℕ → Type) where
  same : ∀ a, O a → O a → Prop
  rim : ∀ a, ℝ → O a
  gate : ∀ a, ℕ → ℝ → O a

/-- The picture is drawn by the code. -/
structure Follows {O : List ℕ → Type} [∀ a, TopologicalSpace (O a)] (P : Picture O) (C : Code O) : Prop where
  cont : ∀ a, Continuous (P.o a)
  inside : ∀ a u, P.o a u ∈ closedBall (0 : ℂ) 1
  same : ∀ a u w, P.o a u = P.o a w ↔ C.same a u w
  onto : ∀ a, ∀ y ∈ sphere (0 : ℂ) 1, ∃ t, P.o a (C.rim a t) = y
  chart : ∀ a i, ContinuousOn (P.m a i) (closedBall 0 1)
  maps : ∀ a i, MapsTo (P.m a i) (closedBall 0 1) (closedBall 0 1)
  inj : ∀ a i, InjOn (P.m a i) (closedBall 0 1)
  glue : ∀ a i t, P.m a i (P.o (a ++ [i]) (C.rim (a ++ [i]) t)) = P.o a (C.gate a i t)
  skeleton : ∀ a i u, ∀ y ∈ closedBall (0 : ℂ) 1, P.m a i y = P.o a u → y ∈ sphere (0 : ℂ) 1
  apart : ∀ a i j, i ≠ j → ∀ y ∈ closedBall (0 : ℂ) 1, ∀ y' ∈ closedBall (0 : ℂ) 1, P.m a i y = P.m a j y' → y ∈ sphere (0 : ℂ) 1
  dense : ∀ a, closedBall (0 : ℂ) 1 ⊆ closure (⋃ i, P.m a i '' ball 0 1)
  mesh : ∀ ε > 0, {a | ε ≤ diam (P.view [] a '' closedBall 0 1)}.Finite

/-- Soft topology: two pictures of one code differ by a homeomorphism of the closed disc. -/
def SoftPictures : Prop :=
  ∀ (O : List ℕ → Type) [∀ a, TopologicalSpace (O a)] [∀ a, CompactSpace (O a)] (C : Code O) (P P' : Picture O),
    Follows P C → Follows P' C → ∃ G : ClosedDisk ≃ₜ ClosedDisk,
      (∀ a u (w : ClosedDisk), w.1 = P.view [] a (P.o a u) → (G w).1 = P'.view [] a (P'.o a u)) ∧
      ∀ a (w : ClosedDisk), w.1 ∈ P.view [] a '' closedBall 0 1 ↔ (G w).1 ∈ P'.view [] a '' closedBall 0 1

/-! The code of a corner path. -/

/-- Side and contour coordinate of the label `t` of the outer circle. The label 0 is the source, the target is at the label `l`; the left side is
the arc from the source counterclockwise to the target. -/
def rimAt (v : CornerPath) (t : ℝ) : Side × ℝ :=
  let l := sidePath v .left 0
  if Int.fract t ≤ l then (.left, (l - Int.fract t) / l) else (.right, (Int.fract t - l) / (1 - l))

/-- Side and contour coordinate of the label `x` (counted from the pinch) of the jump disk number `n`. -/
def gateAt (v : CornerPath) (n : ℕ) (x : ℝ) : Side × ℝ :=
  match jumpEnumeration v n with
  | none => (.left, 0)
  | some j =>
    let up : Bool := decide (0 < sideJump v j.2 j.1)
    let y := Int.fract (if (toBool j.2 != up) = true then x else -x)
    let s := if up = true then y else 1 - y
    (j.2, (1 - s) * contourBefore v j.2 j.1 + s * contourAfter v j.2 j.1)

theorem end_nonneg (v : CornerPath) (a : Side) : 0 ≤ contourEnd v a := by
  unfold contourEnd
  have : 0 ≤ ∑' n, if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then jumpDuration n else 0 :=
    tsum_nonneg fun n => by split_ifs <;> [(unfold jumpDuration; positivity); exact le_rfl]
  have := v.1.toReal_nonneg
  linarith

/-- The occurrence with this side and coordinate, 0 if the coordinate is outside. -/
def occ (v : CornerPath) (u : Side × ℝ) : Occurrence v :=
  if h : 0 ≤ u.2 ∧ u.2 ≤ contourEnd v u.1 then ⟨u, h⟩ else ⟨(u.1, 0), le_rfl, end_nonneg v u.1⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Point of the skeleton of one step, in the numbering of `v` (used with `v` the path of the step). -/
def point (T : TreeSpace Ω) (ω : Ω) {v : CornerPath} (u : Occurrence v) : ℂ := S09.branchPoint (T.branch ω) u.1.1 u.1.2

/-- **One step is drawn by its path**: the outer circle and the circles of all jump disks run through occurrences which are read from the path. -/
def StepDrawn : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω), StepGeometry (T.step ω) →
    (∀ j, RegularDisk (T.disk (T.shift j ω))) →
    (∀ t, (T.disk ω).label t = point T ω (occ (T.path ω) (rimAt (T.path ω) t))) ∧
    (∀ n, (T.piece ω n).isSome → ∀ x, T.map ω n ((T.disk (T.shift n ω)).label x) = point T ω (occ (T.path ω) (gateAt (T.path ω) n x))) ∧
    ∀ n, (T.piece ω n).isSome → InjOn (T.map ω n) (closedBall 0 1)

/-- The turn of the disk at `a` against the piece of the parent: the source at a fresh birth. -/
def turnAt (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : ℝ := if Φ.Fresh z a then Φ.marks z a 0 else 0

/-- The code of a family of paths and turns. -/
def fanCode (v : List ℕ → CornerPath) (s : List ℕ → ℝ) : Code fun a => Occurrence (v a) where
  same a := Contact (v a)
  rim a t := occ (v a) (rimAt (v a) t)
  gate a i t := occ (v a) (gateAt (v a) (bySize (v a) i) (s (a ++ [i]) + t))

def fanPicture (Φ : FanSpace T Z) (v : List ℕ → CornerPath) (z : Z) : Picture fun a => Occurrence (v a) where
  o a u := point T (Φ.node z a) u
  m a i := T.map (Φ.node z a) (bySize (Φ.path z a) i)

theorem fanPicture_view (Φ : FanSpace T Z) (v : List ℕ → CornerPath) (z : Z) : ∀ a b, (fanPicture Φ v z).view b a = Φ.viewFrom z b a
  | [], _ => rfl
  | i :: a, b => by
    change T.map _ _ ∘ (fanPicture Φ v z).view (b ++ [i]) a = T.map _ _ ∘ Φ.viewFrom z (b ++ [i]) a
    rw [fanPicture_view Φ v z a (b ++ [i])]

/-- **Orientation.** A homeomorphism of the sphere which maps the closed unit disc to itself and carries the labels of one regular disk to the
labels of another one keeps the orientation. -/
def TurnDirect : Prop :=
  ∀ (y y' : LoopDisk), RegularDisk y → RegularDisk y' → ∀ (G : ClosedDisk ≃ₜ ClosedDisk) (k : ST1.Sphere ≃ₜ ST1.Sphere),
    (∀ t (w : ClosedDisk), w.1 = y.label t → (G w).1 = y'.label t) →
    (∀ w : ClosedDisk, k (OnePoint.some w.1) = OnePoint.some (G w).1) → P1637.Direct k

end CriticalFK.P1700
