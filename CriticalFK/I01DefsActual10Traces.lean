import CriticalFK.I01DefsMainExperiment
import CriticalFK.S20DefsRecords

/-! Explored segments with their complete fillings, the tracing of one boundary
label (pp.181--184), and the successive explorations inside one offspring disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.I01

/-- The executed steps of one exploration, each with its whole detached filling,
and the unexplored survivor (root = active slot). -/
structure SegmentTrace where
  perimeter : ℕ
  steps : List (F14.Step × S08.Filling)
  survivor : S08.Filling

def pointFilling : S08.Filling := ⟨0, S03.pointDisk⟩

def balancedTrace (c : F14.DiskCode) : SegmentTrace :=
  let g := S19.balancedSegment c
  let F := g.fillings.map fun d => (decodedDisk d).getD pointFilling
  ⟨c.perimeter, g.word.zip F, F[g.word.length]?.getD pointFilling⟩

namespace SegmentTrace

/-- Outward coordinates `h, -b`, both zero at the start. -/
def path (T : SegmentTrace) : S20.IntegerPath := fun t a =>
  ((T.steps.take t.toNat).map fun x =>
    if (S08.forgetStep x.1).1 = (if a = 0 then .left else .right)
    then (S08.forgetStep x.1).2 else 0).sum

def height (T : SegmentTrace) (u : ℕ) : ℤ := T.path u 0
def floor (T : SegmentTrace) (u : ℕ) : ℤ := -T.path u 1 - ((T.perimeter : ℤ) - 1)

/-- Child number `u`; the number of steps names the survivor. -/
def fillingAt (T : SegmentTrace) (u : ℕ) : S08.Filling :=
  (T.steps[u]?.map Prod.snd).getD T.survivor

/-- `H` is strictly between the two ends; equality counts as outside. -/
def Inside (T : SegmentTrace) (H : ℤ) (u : ℕ) : Prop := T.floor u < H ∧ H < T.height u

end SegmentTrace

/-- Boundary slot of the inner disk of a ring at the corner after outer base `m`.
The inner bases are met backwards; an empty run takes the next inner base. -/
def innerSlot (runs : List ℕ) (m : ℕ) : ℕ :=
  (runs.sum - (runs.take m).sum % runs.sum) % runs.sum

/-- The slot of child `u` which adjoins vertex `H`, p.182. `none`: the vertex is
not on the boundary which is passed to this child. -/
def SegmentTrace.apertureSlot (T : SegmentTrace) (u : ℕ) (H : ℤ) : Option ℕ :=
  match T.steps[u]?.map Prod.fst with
  | none => if u = T.steps.length ∧ T.floor u < H ∧ H ≤ T.height u
      then some (T.height u - H + 1).toNat else none
  | some (.bridge .left j) => if T.height u - j < H ∧ H ≤ T.height u
      then some (T.height u - H).toNat else none
  | some (.bridge .right j) => if T.floor u < H ∧ H ≤ T.floor u + j
      then some (T.floor u + j - H).toNat else none
  | some (.face .left runs) =>
      let m := T.height u + runs.length - 1 - H
      if 0 < runs.sum ∧ 1 ≤ m ∧ m < runs.length then some (innerSlot runs m.toNat) else none
  | some (.face .right runs) =>
      let m := T.floor u - H
      if 0 < runs.sum ∧ 0 ≤ m ∧ m + 1 < runs.length
        then some (innerSlot runs.reverse m.toNat) else none

/-- The aperture found by following one label, with the step where it is crossed. -/
structure Aperture where
  kind : S20.TransferKind
  step : ℕ

/-- Follow `H` from state `u` to the past (last state outside, or the initial wall)
or to the future (first state outside, or the survivor), p.183. A bounded loss at
the crossing is still a loss aperture; it has no slot (`apertureSlot = none`). -/
def SegmentTrace.aperture (T : SegmentTrace) (H : ℤ) (past : Bool) (u : ℕ) : Aperture :=
  if ¬ T.Inside H u ∨ T.steps.length < u then ⟨.none,0⟩ else
  if past then
    let S := (Finset.range u).filter fun v => ¬ T.Inside H v
    if h : S.Nonempty then ⟨.positive, S.max' h⟩ else ⟨.initialWall,0⟩
  else
    let S := (Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v
    if h : S.Nonempty then ⟨.negative, S.min' h - 1⟩ else ⟨.survivor, T.steps.length⟩

/-- Where slot `i` of a polygon with `q` slots goes during a word: the child
number and the slot in it. `none`: it was active, paired or deleted (consumed). -/
def slotDestination : ℕ → ℕ → List F14.Step → Option (ℕ × ℕ)
  | _, 0, _ => none
  | _, i+1, [] => some (0,i+1)
  | q, i+1, .bridge .left j :: w =>
      if i < j then some (0,i) else
        (slotDestination (q-(j+2)) (i+1-(j+2)) w).map fun x => (x.1+1,x.2)
  | q, i+1, .bridge .right j :: w =>
      if q < i+2+j then some (0,i+1+j-q) else if q = i+2+j then none else
        (slotDestination (q-(j+2)) ((i+1) % (q-(j+2))) w).map fun x => (x.1+1,x.2)
  | q, i+1, .face .left runs :: w =>
      (slotDestination (q+runs.length-2) (i+1+runs.length-2) w).map fun x => (x.1+1,x.2)
  | q, i+1, .face .right runs :: w =>
      (slotDestination (q+runs.length-2) ((i+1) % (q+runs.length-2)) w).map
        fun x => (x.1+1,x.2)

/-- One balanced segment in the polygon `F` from its slot `i`, with own coins. -/
def segmentFrom (F : S08.Filling) (i : ℕ) (coins : List Bool) : Option SegmentTrace :=
  if F.1 = 0 then none else
    (reroot F.2 i).map fun E => balancedTrace (diskCode E fun k => coins[k]?.getD false)

/-- The unexplored polygons inside one offspring disk `J`, named by finite
lists, and the present place of every original slot of `J`. -/
structure PolygonState where
  keys : List (List ℕ)
  polygon : List ℕ → Option S08.Filling
  place : ℕ → Option (List ℕ × ℕ)

def initialPolygons (J : S08.Filling) : PolygonState :=
  ⟨[[]], fun q => if q = [] then some J else none, fun y => if y < J.1 then some ([],y) else none⟩

/-- A started run: name and filling of its polygon, its first slot, its trace. -/
structure HelperRun where
  key : List ℕ
  filling : S08.Filling
  slot : ℕ
  trace : SegmentTrace

def PolygonState.run (P : PolygonState) (seed : Option ℕ) (coins : List Bool) :
    Option HelperRun := do
  let x ← seed.bind P.place
  let F ← P.polygon x.1
  let T ← segmentFrom F x.2 coins
  return ⟨x.1,F,x.2,T⟩

/-- The explored polygon is replaced by its children and its survivor; the
original slots which were not consumed are passed on with their order. -/
def PolygonState.after (P : PolygonState) (k : ℕ) (r : HelperRun) : PolygonState where
  keys := P.keys.erase r.key ++ (List.range (r.trace.steps.length+1)).map fun v => r.key ++ [k,v]
  polygon q := if q = r.key then none else
    if h : ∃ v ≤ r.trace.steps.length, q = r.key ++ [k,v] then some (r.trace.fillingAt h.choose)
    else P.polygon q
  place y := (P.place y).bind fun x => if x.1 = r.key then
      (slotDestination r.filling.1 ((x.2 + r.filling.1 - r.slot) % r.filling.1)
        (r.trace.steps.map Prod.fst)).map fun w => (r.key ++ [k,w.1],w.2)
    else some x

/-- The state before prescription `k`; prescriptions are treated in order. -/
def polygonsBefore (J : S08.Filling) (seed : ℕ → Option ℕ) (coins : ℕ → List Bool) :
    ℕ → PolygonState
  | 0 => initialPolygons J
  | k+1 =>
      let P := polygonsBefore J seed coins k
      match P.run (seed k) (coins k) with
      | none => P
      | some r => P.after k r

def helperRun (J : S08.Filling) (seed : ℕ → Option ℕ) (coins : ℕ → List Bool) (k : ℕ) :
    Option HelperRun := (polygonsBefore J seed coins k).run (seed k) (coins k)

/-- Largest `m` for which the `m` original slots after `y` (counterclockwise, or
clockwise) lie consecutively, in order, in one polygon next to the image of `y`. -/
def PolygonState.margin (P : PolygonState) (J : S08.Filling) (y : ℕ) (ccw : Bool) : ℕ :=
  match P.place y with
  | none => 0
  | some x => match P.polygon x.1 with
    | none => 0
    | some F => Nat.findGreatest (fun m => ∀ s ≤ m,
        P.place (if ccw then (y+s) % J.1 else (y+s*(J.1-1)) % J.1) =
          some (x.1, if ccw then (x.2+s) % F.1 else (x.2+s*(F.1-1)) % F.1)) (min J.1 F.1)

example : slotDestination 6 1 [.bridge .left 1] = some (0,0) := by decide
example : slotDestination 6 2 [.bridge .left 1] = none := by decide
example : slotDestination 6 3 [.bridge .left 1] = none := by decide
example : slotDestination 6 4 [.bridge .left 1] = some (1,1) := by decide
example : slotDestination 6 5 [.bridge .right 1] = some (0,0) := by decide
example : slotDestination 6 4 [.bridge .right 1] = none := by decide
example : slotDestination 6 3 [.bridge .right 1] = none := by decide
example : slotDestination 6 2 [.bridge .right 1] = some (1,2) := by decide
example : slotDestination 6 1 [.face .left [0]] = none := by decide
example : slotDestination 6 5 [.face .right [0]] = none := by decide
example : slotDestination 6 1 [.face .left [0,2,1]] = some (1,2) := by decide
example : innerSlot [1,2,1] 1 = 3 := by decide
example (J : S08.Filling) (seed : ℕ → Option ℕ) (coins : ℕ → List Bool) :
    polygonsBefore J seed coins 0 = initialPolygons J := rfl

end CriticalFK.I01
