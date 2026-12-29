import CriticalFK.I01DefsIncidence
import CriticalFK.S08DefsIncidence

/-! The target-retaining finite exploration reads the original Tutte darts.
The selectors below solve finite incidence equations, never probability bounds
or limiting conclusions. Failure is retained as `none`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

def sideNumber {n : ℕ+} {M : ST1.Decorated n} : S03.TutteSide M → ℕ
  | .inl t => 2 * flagNumber t
  | .inr q => 2 * sInf {i | ∃ t, flagNumber t = i ∧ S03.triangleOf M t = q} + 1

/-- The initial vertex of an oriented Tutte dart, in the original flag sphere. -/
def sideOrigin {n : ℕ+} (M : ST1.Decorated n) :
    S03.TutteSide M → ST1.FlagSphere M.1.val
  | .inl t => ST1.flagInclusion M.1.val t
      (ST1.triangleCorner (if t.2 then 2 else 0))
  | .inr q => let t := S03.triangleFlag M q
      ST1.flagInclusion M.1.val (S03.seam M t)
        (ST1.triangleCorner (if t.2 then 2 else 0))

def EmbeddedDisk.point {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :=
  ST1.flagInclusion M.1.val D.anchor (ST1.triangleCorner (if D.blue then 0 else 2))

def EmbeddedDisk.boundary {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) : List ℕ :=
  (List.range D.filling.1).filterMap fun i =>
    (S03.boundaryDart D.filling.2 i).map (sideNumber ∘ D.dart)

/-- The two lists are ordered from the target towards the active edge. The left
list is the arc from the source COUNTERCLOCKWISE to the target, as in S07, S09
and S48: a left bridge detaches the slots just after the active one, which are
the ones of the first disk in `bridgeNext`. -/
def frameAt (boundary : List ℕ) (source target : ℕ) : S08.SlotFrame :=
  let p := boundary.length
  let xs := boundary.rotate (target % p)
  let s := (source + p - target % p) % p
  ⟨xs[0]?.getD 0, xs[s]?.getD 0, (xs.drop (s+1)).reverse, (xs.take s).drop 1⟩

example : frameAt [0,1,2,3,4,5] 3 0 = ⟨0, 3, [5,4], [1,2]⟩ := by decide
example : (frameAt [10,11,12,13,14] 0 2).slots.reverse =
    [10,11,12,13,14].rotate 3 := by decide
example : S08.applySlot (frameAt [0,1,2,3,4,5] 3 0) (.bridge .left 0 4) =
    some ⟨0,5,[],[1,2]⟩ := by decide
example : S08.applySlot (frameAt [0,1,2,3,4,5] 3 0) (.bridge .right 0 2) =
    some ⟨0,1,[5,4],[]⟩ := by decide

structure PeelState {n : ℕ+} (M : ST1.Decorated n) where
  disk : EmbeddedDisk M
  frame : S08.SlotFrame

def PeelState.Valid {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) : Prop :=
  Function.Injective z.disk.dart ∧ z.frame.Valid ∧
  ∃ i, z.frame.slots.reverse = z.disk.boundary.rotate i

/-- Equality of the entire pointed combinatorial map. The old root of the
survivor is immaterial; the active occurrence specifies the pointed root. -/
def ActiveModel {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M)
    {α : Type} (flip next : α → α) (crossed : α → Prop) (root : α)
    (e : α ≃ S03.DiskDart z.disk.filling.2) : Prop :=
  (∀ a, e (flip a) = S03.diskFlip z.disk.filling.2 (e a)) ∧
  (∀ a, e (next a) = S03.diskNext z.disk.filling.2 (e a)) ∧
  (∀ a, crossed a ↔ S03.diskCrossed z.disk.filling.2 (e a)) ∧
  sideNumber (z.disk.dart (e root)) = z.frame.active

/-- Exact bridge decomposition, including the two point-disk anchors. -/
def EmbeddedBridge {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M)
    (D E : EmbeddedDisk M) : Prop :=
  ∃ e : BridgeDart D.filling.2 E.filling.2 ≃ S03.DiskDart z.disk.filling.2,
    ActiveModel z (bridgeFlip D.filling.2 E.filling.2)
      (bridgeNext D.filling.2 E.filling.2)
      (bridgeCrossed D.filling.2 E.filling.2) (.inr false) e ∧
    (∀ a, D.dart a = z.disk.dart (e (.inl (.inl a)))) ∧
    (∀ a, E.dart a = z.disk.dart (e (.inl (.inr a)))) ∧
    D.blue = z.disk.blue ∧ E.blue = z.disk.blue ∧
    (D.filling.1 = 0 → D.point = sideOrigin M (z.disk.dart (e (.inr true)))) ∧
    (E.filling.1 = 0 → E.point = sideOrigin M (z.disk.dart (e (.inr false))))

/-- The complete exposed ring, with its prescribed physical direction. -/
def EmbeddedFace {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1)) (s : F14.Side) (runs : List ℕ)
    (D E : EmbeddedDisk (ST1.representative x.1.1)) : Prop :=
  0 < runs.length ∧ runs.sum = D.filling.1 ∧
  E.filling.1 + 2 = z.disk.filling.1 + runs.length ∧
  let w := runWord s runs
  ∃ e : FaceDart D.filling.2 E.filling.2 w.length ≃ S03.DiskDart z.disk.filling.2,
    ActiveModel z (faceFlip D.filling.2 E.filling.2)
      (faceNext D.filling.2 E.filling.2 w)
      (faceCrossed D.filling.2 E.filling.2) (.inl (.inr false)) e ∧
    (∀ a, D.dart a = z.disk.dart (e (.inl (.inl (.inl a))))) ∧
    (∀ a, E.dart a = z.disk.dart (e (.inl (.inl (.inr a))))) ∧
    D.blue = !z.disk.blue ∧ E.blue = z.disk.blue ∧
    ∃ i : Fin w.length, ∃ t,
      z.disk.dart (e (.inr (i,w[i]))) = .inl t ∧
      s = (if physicalDirection x t then .right else .left) ∧
      (D.filling.1 = 0 → D.point = ST1.flagInclusion
        (ST1.representative x.1.1).1.val t
        (ST1.triangleCorner (if D.blue then 0 else 2)))

structure PeelEvent {n : ℕ+} (M : ST1.Decorated n) where
  step : F14.Step
  instruction : S08.SlotInstruction
  child : EmbeddedDisk M
  after : PeelState M

/-- Both the exact map surgery and the owner's slot interpreter must agree.
The source and target are occurrences, so repeated physical vertices are safe. -/
def IsPeelEvent {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1))
    (a : PeelEvent (ST1.representative x.1.1)) : Prop :=
  z.Valid ∧ a.after.Valid ∧ S08.applySlot z.frame a.instruction = some a.after.frame ∧
  S08.lengthStep z.frame.lengths a.step = some a.after.frame.lengths ∧
  match a.step, a.instruction with
  | .bridge s j, .bridge s' j' paired => s = s' ∧ j = j' ∧ j = a.child.filling.1 ∧
      (if s = .left then EmbeddedBridge z a.child a.after.disk
        else EmbeddedBridge z a.after.disk a.child) ∧
      ∃ d, sideNumber (z.disk.dart d) = z.frame.active ∧
        sideNumber (z.disk.dart (S03.diskFlip z.disk.filling.2 d)) = paired
  | .face s runs, .face s' degree replacement coincide =>
      s = s' ∧ degree = runs.length ∧ EmbeddedFace x z s runs a.child a.after.disk ∧
      (∀ v ∈ replacement, v ∈ a.after.disk.boundary ∧ v ∉ z.disk.boundary) ∧
      (coincide = true ↔ ∃ d, sideNumber (z.disk.dart d) = z.frame.active ∧
        sideOrigin (ST1.representative x.1.1) (z.disk.dart d) =
        sideOrigin (ST1.representative x.1.1)
          (z.disk.dart (S03.diskFlip z.disk.filling.2 d)))
  | _, _ => False

def nextPeel {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1)) :
    Option (PeelEvent (ST1.representative x.1.1)) :=
  if h : ∃ a, IsPeelEvent x z a then some h.choose else none

def peelTrace {k : ℕ} (x : FiniteSample k) : ℕ →
    PeelState (ST1.representative x.1.1) → List (PeelEvent (ST1.representative x.1.1))
  | 0, _ => []
  | fuel+1, z => match nextPeel x z with
      | none => []
      | some a => a :: peelTrace x fuel a.after

/-- Every move removes at least one original edge; 6n bounds all Tutte darts.
Termination before this guard is an explicit finite-realization obligation. -/
def routeTrace {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (source target : ℕ) :=
  peelTrace x (6 * (k+1) + 1) ⟨D, frameAt D.boundary source target⟩

/-- Adapter to the owner's full-filling exploration. The last payload is the
unexplored survivor; it is never replaced by a perimeter or triangle count. -/
def finiteRoute {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (source target : ℕ) :
    S08.FiniteExploration :=
  let tr := routeTrace x D source target
  let last := (tr.getLast?).map (fun a => a.after.disk.filling) |>.getD D.filling
  let payload := tr.map (fun a => a.child.filling) ++ [last]
  ⟨(frameAt D.boundary source target).lengths, tr.map (·.step), fun i => payload[i]?⟩

theorem nextPeel_spec {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1))
    (h : ∃ a, IsPeelEvent x z a) :
    ∃ a, nextPeel x z = some a ∧ IsPeelEvent x z a :=
  ⟨h.choose, by simp [nextPeel, h], h.choose_spec⟩

theorem finiteRoute_payload {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (s t : ℕ) :
    (finiteRoute x D s t).word = (routeTrace x D s t).map (·.step) := rfl

end CriticalFK.I01
