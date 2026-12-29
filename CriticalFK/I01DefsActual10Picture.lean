import CriticalFK.I01DefsActual10Model
import CriticalFK.I01DefsActual10Ordinary

/-! The ordinary sample of Lemma 10.15 drawn in its joined sphere, and the near and far
pieces of p.192 as closed unions of original flags and edges. The pieces are read from the
sample alone; no limit, no separator and no disjointness enters their definition. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

section Drawing
variable {n : ℕ+} {M : ST1.Decorated n}

/-- One step of an exploration drawn in the map: the detached child and the next polygon,
read from its active slot (the embedded form of `TargetSplit`). -/
def EmbeddedStep (T : EmbeddedDisk M) (g : F14.Step) (child next : EmbeddedDisk M) : Prop :=
  match g with
  | .bridge .left j => j = child.filling.1 ∧ EmbeddedBridge T.rootState child next
  | .bridge .right j => j = child.filling.1 ∧ ∃ D, EmbeddedReroot D next (next.filling.1-1) ∧
      EmbeddedBridge T.rootState D child
  | .face side runs => ∃ E, EmbeddedReroot E next (ringRoot side runs.length next.filling.1) ∧
      EmbeddedFaceModel T child E side runs

/-- The polygons and the children along a list of executed steps, and the last polygon. -/
def embeddedRun : List (F14.Step × S08.Filling) → EmbeddedDisk M →
    List (EmbeddedDisk M × EmbeddedDisk M) × EmbeddedDisk M
  | [], T => ([],T)
  | x :: w, T =>
    if h : ∃ q : EmbeddedDisk M × EmbeddedDisk M,
        q.1.filling = x.2 ∧ EmbeddedStep T x.1 q.1 q.2 then
      ((T,h.choose.1) :: (embeddedRun w h.choose.2).1, (embeddedRun w h.choose.2).2)
    else ([],T)

/-- A trace together with its drawing. -/
structure DrawnTrace (M : ST1.Decorated n) where
  trace : SegmentTrace
  states : List (EmbeddedDisk M × EmbeddedDisk M)
  last : EmbeddedDisk M

def drawTrace (S : SegmentTrace) (T : EmbeddedDisk M) : DrawnTrace M :=
  ⟨S, (embeddedRun S.steps T).1, (embeddedRun S.steps T).2⟩

def EmbeddedDisk.slotTrace (T : EmbeddedDisk M) (i : ℕ) : Set (ST1.FlagSphere M.1.val) :=
  ((S03.boundaryDart T.filling.2 i).map fun a => tutteSideTrace M (T.dart a)).getD {T.tip}

/-- Boundary edges whose cyclic distance from slot `x` lies in `S`. -/
def EmbeddedDisk.arc (T : EmbeddedDisk M) (x : ℕ) (S : Set ℕ) : Set (ST1.FlagSphere M.1.val) :=
  let q := T.filling.1
  ⋃ (i : ℕ) (_ : i < q ∧ min ((i+(q-x%q))%q) ((x+(q-i))%q) ∈ S), T.slotTrace i

namespace DrawnTrace
variable (G : DrawnTrace M)

def state (u : ℕ) : EmbeddedDisk M := (G.states[u]?.map Prod.fst).getD G.last
/-- Child number `u`; the number of steps names the survivor. -/
def child (u : ℕ) : EmbeddedDisk M := (G.states[u]?.map Prod.snd).getD G.last

/-- The trunk piece of step `u`: its exposed flag faces, its active edge, the next one. -/
def exposed (u : ℕ) : Set (ST1.FlagSphere M.1.val) :=
  (⋃ t ∈ (G.state u).flags \ ((G.child u).flags ∪ (G.state (u+1)).flags),
    range (ST1.flagInclusion M.1.val t)) ∪
  (G.state u).slotTrace 0 ∪ (G.state (u+1)).slotTrace 0

/-- Edges of polygon `u` with an end at a label of `S`. Slot `i ≥ 1` joins the vertices
`height u - (i-1)` and `height u - i`. -/
def frontier (u : ℕ) (S : Set ℤ) : Set (ST1.FlagSphere M.1.val) :=
  ⋃ (i : ℕ) (_ : 1 ≤ i ∧ i < (G.state u).filling.1 ∧
    (G.trace.height u - i ∈ S ∨ G.trace.height u - i + 1 ∈ S)), (G.state u).slotTrace i

def trunk (U : Set ℕ) : Set (ST1.FlagSphere M.1.val) := ⋃ u ∈ U, G.exposed u
def born (U : Set ℕ) : Set (ST1.FlagSphere M.1.val) := ⋃ u ∈ U, (G.child u).cell

/-- Labels within `q` of one of the two tip heights at time `u`. -/
def tipBand (u : ℕ) (q : ℝ) : Set ℤ :=
  {L | |((L - G.trace.height u : ℤ) : ℝ)| ≤ q ∨ |((L - G.trace.floor u : ℤ) : ℝ)| ≤ q}

end DrawnTrace

/-- A set with all closed flags and all edges OF THE DISK `D` which meet it; iterated: finitely
many star enlargements, p.193. The triangulation outside of the disk is not used (p.194): all
triangles of the cap contain one red point. -/
def EmbeddedDisk.starHull (D : EmbeddedDisk M) (S : Set (ST1.FlagSphere M.1.val)) :
    Set (ST1.FlagSphere M.1.val) :=
  S ∪ (⋃ (t : ST1.Flag n) (_ : t ∈ D.flags ∧
      (range (ST1.flagInclusion M.1.val t) ∩ S).Nonempty), range (ST1.flagInclusion M.1.val t)) ∪
    ⋃ (a : S03.DiskDart D.filling.2) (_ : (tutteSideTrace M (D.dart a) ∩ S).Nonempty),
      tutteSideTrace M (D.dart a)

end Drawing

section Pieces
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)

def drawnMain : DrawnTrace (ST1.representative J.sample.1) := drawTrace y.trace (Coloured.interiorAt red J)

/-- The offspring disk of the designated aperture, read from the source slot. -/
def drawnOffspring : EmbeddedDisk (ST1.representative J.sample.1) :=
  let K := (drawnMain red y J).child (y.aperture e r).step
  if h : ∃ E, EmbeddedReroot K E y.source then h.choose else K

def drawnHelper : DrawnTrace (ST1.representative J.sample.1) :=
  drawTrace (((targetedView e r y).charge.map fun q => q.run.trace).getD ⟨0,[],pointFilling⟩)
    (drawnOffspring red e r y J)

/-- Main steps outside the outer cuts, without the step of the offspring disk in use. -/
def farSteps : Set ℕ :=
  {u | (u < y.base - outerCut e r false ∨
      (y.base + outerCut e r true ≤ u ∧ u < y.trace.steps.length)) ∧
    (e.hasHelper = true → u ≠ (y.aperture e r).step)}

def gapSteps : Set ℕ := Ico (y.base - innerCut e r) (y.base + innerCut e r)

/-- Near and far pieces, p.192. The far set contains the exterior of the disk with its rim;
for an initial wall only the rim outside the open band of radius `D P` about the label. The
offspring disk in use is in no far piece; its pinch and its boundary outside the band are.
Repair K49: on the rim of the disk in use the far arc begins at `(D - v) P` in place of `D P` and the
near arc ends at `2 v P` in place of `v P` (the "enlarged near arcs" of p.194): a record fixes positions on this rim only up to `0.61 v P`. -/
def passagePieces : S20.NearFarPieces (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let G := drawnMain red y J
  let I := drawnHelper red e r y J
  let A := (y.aperture e r).step
  let K := G.child A
  let H := y.trace.label y.base e.half.coordinate
  let x := (y.trace.apertureSlot A H).getD 0
  let v : ℝ := (e.regime.v : ℝ)*P
  let R : ℝ := (e.regime.D : ℝ)*P
  let R' : ℝ := min R (((e.regime.D : ℝ) - (e.regime.v : ℝ))*P)
  let near : Set ℤ := {L | |((L-H : ℤ) : ℝ)| ≤ v}
  let away : Set ℤ := {L | R ≤ |((L-H : ℤ) : ℝ)|}
  let helper := fun S : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) =>
    if e.hasHelper then S else ∅
  let tail := Ico (helperOuterCut e r) I.trace.steps.length
  { mainGap := G.trunk (gapSteps e r y)
    gapOffspring := G.born (gapSteps e r y)
    innerFrontierBands := G.frontier (y.base - innerCut e r) (G.tipBand y.base (2*v)) ∪
      G.frontier (y.base + innerCut e r) (G.tipBand y.base (2*v))
    seamNearBand := if e.kind = .initialWall then G.frontier 0 near else
      helper (K.arc x {k | (k : ℝ) ≤ 2*v} ∪
        if e.kind = .positive then G.frontier (A+1) near else ∅)
    helperGap := helper (I.trunk (Iio (helperInner e r)) ∪ I.born (Iio (helperInner e r)))
    helperInnerBands := helper (I.frontier 0 (I.tipBand 0 (2*v)) ∪
      I.frontier (helperInner e r) (I.tipBand 0 (2*v)))
    mainOuter := G.trunk (farSteps e r y)
    outerOffspringExceptJ := G.born (farSteps e r y) ∪
      if e.hasHelper = true ∧ A = y.trace.steps.length then ∅ else G.last.cell
    retainedPinch := helper ((G.state A).slotTrace 0 ∪ (G.state (A+1)).slotTrace 0)
    seamOutsideOpenBand := helper (K.arc x {k | R' ≤ (k : ℝ)} ∪
      if e.kind = .positive then G.frontier (A+1) away else ∅)
    helperTail := helper (I.trunk tail)
    helperTailOffspring := helper (I.born tail ∪ I.last.cell)
    exteriorWithRetainedRim := if e.kind = .initialWall then
        (G.state 0).slotTrace 0 ∪ G.frontier 0 away
      else closure ((Coloured.interiorAt red J).cell)ᶜ }

/-- pp.192--193. A valid separator of cost at most `budget` in the joined sphere, with the
near set inside, the far set outside its closed side, and `m` star enlargements of its real
edges away from both sets. The coins of the balanced exploration play no role in it. -/
def ProtectedSeparator (m : ℕ) (budget : ℝ) : Prop :=
  ∃ J, Coloured.joinedAt red y.main.2 = some J ∧ ∃ j : ℕ,
    let g := Coloured.geometryOf J red 1 (fun _ => false)
    let w := g.candidates j
    let Z := passagePieces red e r P y J
    S19.ValidSeparator g w ∧ S19.separatorCost w ≤ budget ∧
    J.place '' S20.nearSet Z ⊆ w.side ∧ Disjoint (J.place '' S20.farSet Z) (closure w.side) ∧
    Disjoint ((Coloured.interiorAt red J).starHull^[m] (J.place ⁻¹' w.realTrace))
      (S20.nearSet Z ∪ S20.farSet Z)

end Pieces

theorem ProtectedSeparator.mono {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {m : ℕ}
    {b c : ℝ} (h : ProtectedSeparator red e r P y m b) (hbc : b ≤ c) :
    ProtectedSeparator red e r P y m c := by
  obtain ⟨J,hJ,j,hv,hc,hr⟩ := h
  exact ⟨J,hJ,j,hv,hc.trans hbc,hr⟩

end CriticalFK.I01
