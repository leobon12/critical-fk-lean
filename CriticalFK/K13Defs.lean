import CriticalFK.S11DefsExperiment
import CriticalFK.S16DefsConformal
import CriticalFK.I01DefsFieldCompanion
import CriticalFK.I01DefsRawSurface
import CriticalFK.I01DefsObservations

/-! K13: **the tree of a limit surface is an exploration of its sphere** (p. 110; Sections 5.16--5.18; input X = (T,E), p. 125).
`HasExploration Λ` is a property of the law Λ of the embedded input only. It corrects `P598.IsRealization`:
* everything is said about ONE surface in the chart `marks`; no unit and no orientation bit is left free;
* every address has a VISIT: which canonical caller, towards which target, from which time on, and where its rim was touched;
* the touching point: labels of a fresh disk are fractions of its rim counted from the point where the route of the parent touched it;
* the root point ρ on the central loop, from which the labels of BOTH roots are counted;
* the direction bit of the two roots is one bit (the coin of the central loop), although their interior sides are opposite.
Side `left` is the arc counterclockwise from the tip to the target, in I01 (`frameAt`), S48 (`Rim`), S07 and S05 alike. A loop on
the side `right` has the height c - 2 inside (`S07.LabelRule`, `S05.birthSide`), so its interior is `Wall.left`, and its direction bit is true.

This file imports nothing above `I01DefsSurface`. So the text can stand in `IsRawChartExtraction` and `IsUnitChartExtraction` as it is. The first
section has copies of small definitions of I01 and P598; `K13Same.lean` proves by `rfl` that they are the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

/-! ### Copies of small definitions (`K13Same.lean`) -/

/-- `I01.SurfaceInput`: tree, marked sphere with central loop, height, places of the cells. -/
abbrev Input := S12.PrimaryInput × ((S09.SphereMarked × ℝ) × (S12.Address → ℕ → Bool))

/-- `I01.gaugeMap .marks`: the Möbius map which sends the three marks to 0, 1, ∞. -/
def frame (s : S09.SphereSample) : ST1.Sphere ≃ₜ ST1.Sphere := S16.prescribedNormalization s.2
/-- `I01.gaugeTarget .marks`: state and loops in this chart. -/
def framed (s : S09.SphereSample) : ST2.State × ST3.LoopCollection :=
  (ST2.resampledState s.1.1 s.2,ST3.mapCollection (S16.prescribedNormalization s.2) s.1.2)
/-- `P598.realField .marks`: the real field of the input with its height. -/
def realField (v : Input) : PlaneField := shift (ST2.localField 2 (framed v.2.1.1.1).1.1) v.2.1.2

/-- `I01.markBlue`, `I01.wallBlue`, `I01.flipSample`, `I01.paintSample`: the colours of the map on the walls (p. 142). -/
def markBlue (s : S09.SphereMarked) : Prop := s.1.2 0 ∈ S08.sideDomain s.2.1 s.2.2
def wallBlue (L : ST3.Loop) (p : ST1.Sphere) (w : S10.WallSample) : Prop :=
  ∃ n, (w.2 n).isSome = true ∧ (S10.selectedWall w.2 n).loop = L ∧
    ∃ s : Side, p ∈ (S10.selectedWall w.2 n).side s ∧ ∃ k : ℤ, (S10.selectedWall w.2 n).datum s = 4 * k * S10.heightGap
def flipSample (w : S10.WallSample) : S10.WallSample :=
  (w.1.raise (2 * S10.heightGap),fun n => if (w.2 n).isSome = true then
    some ⟨(S10.selectedWall w.2 n).loop,(S10.selectedWall w.2 n).leftPoint,((S10.selectedWall w.2 n).level + 2) % 4⟩ else none)
def paintSample (f : ST1.Sphere ≃ₜ ST1.Sphere) (s : S09.SphereMarked) (w : S10.WallSample) : S10.WallSample :=
  if wallBlue (s.2.1.map f) (f (s.1.2 0)) w ↔ markBlue s then w else flipSample w

/-- `I01.ballUnion`. -/
def ballUnion (i : ℕ) : Set ST1.Sphere := I01.region ((Encodable.decode (α := I01.RegionCode) i).getD []) 0

/-- `P598.below'`: address b below the caller a; the addresses which begin with 0 belong to the red root. -/
def below' (a b : S12.Address) : S12.Address :=
  if a = [] then match b with
    | [] => []
    | i :: tail => (i + 1) :: tail
  else a ++ b
/-- `P598.kid`: child number i. -/
def kid (a : S12.Address) (i : ℕ) : S12.Address := below' a [i]

def nodeAt (v : Input) (a : S12.Address) : Option S12.PrimaryNode :=
  match v.1 a with | .inl _ => none | .inr p => some p
def sideOf (p : S12.PrimaryNode) (k : Fin 2) (t : ℝ≥0) : ℝ := p.2.2.2.2.2.2.1 t k
def lifeOf (p : S12.PrimaryNode) : ℝ≥0∞ := p.2.2.2.2.1
def signOf (p : S12.PrimaryNode) : Bool × Bool := (p.2.1,p.2.2.1)
def sourceOf (p : S12.PrimaryNode) : ℝ := p.2.2.2.1

/-- `P598.placed`, `I01.cellSet`: the closed cell whose places the input shows. -/
def placed (v : Input) (a : S12.Address) : Set ST1.Sphere := {z | ∀ i, z ∈ ballUnion i → v.2.2 a i = true}
/-- `P598.core .marks`: the limit of the late descendants, in the chart `marks`. -/
def core (v : Input) (a : S12.Address) : Set ST1.Sphere :=
  frame v.2.1.1.1 '' ⋂ n : ℕ, closure (⋃ e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
    (nodeAt v (below' a e)).isSome = true}, placed v (below' a e))

/-- `P598.Slice`: (signed field, real field, number of the root ring, chart of every caller), source and target list of every caller. -/
abbrev Slice := (S10.AuxiliaryField × PlaneField × ℕ × (ℕ → S11.QuantumChart)) × (ℕ → S11.CallerEndpoints)
def gather (σ : ℕ → Slice) : S11.ComparisonSample :=
  (⟨fun s => (σ s).1.1,fun s => (σ s).1.2.1,fun s => (σ s).1.2.2.1,fun s => (σ s).1.2.2.2⟩,fun s => (σ s).2)
def alone (σ : Slice) : S11.ComparisonSample := gather fun _ => σ
/-- Graph depth of the walls, by its formula (`S11.IsGraphDepth`). -/
def depth : S11.DepthReader := fun S root j =>
  ⨅ x : {x : Sph // x ∈ S11.wallTrace S root}, ⨅ y : {y : Sph // y ∈ S11.wallTrace S j},
    S11.localWallDistance S univ (root,x.val) (j,y.val)
def present (σ : Slice) (n : ℕ) : Prop := S11.Present depth (alone σ).1 0 n
def caller (σ : Slice) (n : ℕ) : S11.UnroutedCaller := S11.slotCaller depth (alone σ).1 0 n
def branchOf (σ : Slice) (n j : ℕ) : S07.CriticalBranch := S11.fullBranch depth (alone σ) 0 n (((alone σ).2 0 n).2 j)

/-! ### Explorations -/

/-- Signed field J', real field, number of the central wall, charts of the callers. -/
abbrev Base := S10.AuxiliaryField × PlaneField × ℕ × (ℕ → S11.QuantumChart)

/-- An exploration: base, source and target list of every caller (`P598.Slice`), and the root point ρ on the central loop. -/
abbrev Data := Slice × Sph

/-- Callers which a tree can visit: sides of loops (kind 0) and returns (kind 2), not the cells of half a layer (kind 1). -/
def Met (σ : Slice) (n : ℕ) : Prop := present σ n ∧ (caller σ n).kind ≠ 1

def quantum (σ : Slice) (n : ℕ) : S11.QuantumChart := (alone σ).1.quantum 0 n
def rim (σ : Slice) (n : ℕ) : Measure ℂ := (quantum σ n).disk.2.2
def source (σ : Slice) (n : ℕ) : ℂ := ((alone σ).2 0 n).1
def target (σ : Slice) (n i : ℕ) : ℂ := ((alone σ).2 0 n).2 i

/-- Length of the arc of the circle counterclockwise from x to y. -/
def arc (ν : Measure ℂ) (x y : ℂ) : ℝ := (S04.arcMeasure ν x y univ).toReal

/-- The visit of an address: the canonical caller n, the target number to which its route runs, the time at which this address
begins on this branch (0 for a fresh caller), the part of the disk of n which is left then, the bits of the node, and, for a fresh
caller, the point of the circle where its rim was touched (slot 0 of the finite disk). -/
structure Visit where
  caller : ℕ
  goal : ℕ
  start : ℝ≥0
  part : Set ℂ
  fresh : Bool
  positive : Bool
  up : Bool
  touch : ℂ

namespace Visit
variable (σ : Slice) (V : Visit)

/-- The branch of Section 5 from the source of the caller to the goal, in the signed field. -/
def branch : S07.CriticalBranch := branchOf σ V.caller V.goal
def path : S07.CornerPath := S07.branchPath (V.branch σ)
/-- Length of one side between tip and goal at time t of the branch. -/
def len (a : S07.Side) (t : ℝ≥0) : ℝ := S07.sidePath (V.path σ) a t

/-- Height of the target i on one side: length of the rim between i and the goal (heights count from the goal). -/
def height (a : S07.Side) (i : ℕ) : ℝ :=
  match a with
  | .left => arc (rim σ V.caller) (target σ V.caller i) (target σ V.caller V.goal)
  | .right => arc (rim σ V.caller) (target σ V.caller V.goal) (target σ V.caller i)

/-- Place of the target i on the rim at the start: length counterclockwise from the tip; `none` if it was cut off before.
Original slots are those below the running minimum of their side. -/
def spot (i : ℕ) : Option ℝ :=
  if V.height σ .right i < sInf (V.len σ .right '' Iic V.start) then some (V.len σ .left V.start + V.height σ .right i)
  else if V.height σ .left i < sInf (V.len σ .left '' Iic V.start) then
    some (V.len σ .left V.start - V.height σ .left i) else none

/-- The source of a fresh caller as a fraction of the rim, counted counterclockwise from the touching point. -/
def sourceNumber : ℝ :=
  if V.fresh then S04.lengthTurn (rim σ V.caller) V.touch (source σ V.caller) else 0

/-- Label of the target i: fraction of the rim from slot 0, and 1 if the target is not on the rim (`I01.callerNode`). -/
def label (i : ℕ) : ℝ :=
  match V.spot σ i with
  | none => 1
  | some z => Int.fract (V.sourceNumber σ + z / (V.len σ .left V.start + V.len σ .right V.start))

/-- What the node p at the address a shows of the visit: birth number, sign, direction, source, lifetime, area, both sides,
labels, order of the labels. This fixes p. Lengths and times have the units of the real field with its height. -/
structure Shows (a : S12.Address) (p : S12.PrimaryNode) : Prop where
  birth : p.1 = Encodable.encode a
  sign : signOf p = (V.positive,V.up)
  source : sourceOf p = V.sourceNumber σ
  life : lifeOf p = (V.path σ).1 - V.start
  area : p.2.2.2.2.2.1 = ((quantum σ V.caller).disk.2.1 : Measure ℂ) V.part
  sides : ∀ t, sideOf p 0 t = V.len σ .left (V.start + t) ∧ sideOf p 1 t = V.len σ .right (V.start + t)
  labels : ∀ i, p.2.2.2.2.2.2.2.1 i = .inr (V.label σ i)
  order : ∀ i, p.2.2.2.2.2.2.2.2 i = .inr (if V.label σ i.unpair.1 ≤ V.label σ i.unpair.2 then 0 else 1)

/-- A fresh visit of the caller n, whose rim was touched at the point z of the sphere. -/
structure Enters (n : ℕ) (positive up : Bool) (z : Sph) : Prop where
  caller : V.caller = n
  goal : V.goal = 0
  start : V.start = 0
  part : V.part = Metric.ball 0 1
  fresh : V.fresh = true
  positive : V.positive = positive
  up : V.up = up
  circle : V.touch ∈ S04.boundaryCircle
  touch : (quantum σ n).embed V.touch = z

def size (j : ℝ≥0 × S07.Side) : ℝ := |S07.sideJump (V.path σ) j.2 j.1|

/-- Jumps of the branch after the start of the visit. -/
def Later (j : ℝ≥0 × S07.Side) : Prop := S07.IsJump (V.path σ) j ∧ V.start < j.1

/-- j is the jump of the child number i: exactly i later jumps are larger, and no other one has the same size. -/
def Cut (i : ℕ) (j : ℝ≥0 × S07.Side) : Prop :=
  V.Later σ j ∧ {l | V.Later σ l ∧ V.size σ j < V.size σ l}.encard = i ∧ ∀ l, V.Later σ l → V.size σ l = V.size σ j → l = j

/-- The target i lies on the piece which the negative jump j cuts off (`S48.Rim.pass`). -/
def Stays (j : ℝ≥0 × S07.Side) (i : ℕ) : Prop :=
  V.len σ j.2 j.1 < V.height σ j.2 i ∧ V.height σ j.2 i < sInf (V.len σ j.2 '' Iio j.1)

end Visit

/-- n is a caller of σ with the region R, a side of a loop exactly if `positive`; and it has the least such number. -/
def Names (σ : Slice) (R : Set Sph) (positive : Bool) (n : ℕ) : Prop :=
  let Is := fun m => Met σ m ∧ ((caller σ m).kind = 0 ↔ positive = true) ∧ S11.callerRegion (alone σ) 0 m = R
  Is n ∧ ∀ m < n, ¬Is m

/-- W is the visit of the child which V loses at the jump j. The disk enclosed by a loop is a fresh caller. A piece which is cut off keeps
the caller and its list as long as a target is left on it, and the route goes on to the first one; otherwise it is a fresh caller. A fresh
caller is touched where the trunk of the parent is at this time. -/
def Child (σ : Slice) (V : Visit) (j : ℝ≥0 × S07.Side) (W : Visit) : Prop :=
  ∃ c, S07.jumpComponent (V.branch σ) j.1 j.2 = some c ∧
    let part := c.chart '' Metric.ball 0 1
    let R := (quantum σ V.caller).embed '' part
    let z := (quantum σ V.caller).embed ((V.branch σ).exploration.geometry.trunk j.1)
    if 0 < S07.sideJump (V.path σ) j.2 j.1 then
      ∃ n, Names σ R true n ∧ W.Enters σ n true (caller σ n).interiorSide z
    else if ∃ i, V.Stays σ j i then W = ⟨V.caller,sInf {i | V.Stays σ j i},j.1,part,false,false,false,0⟩
    else ∃ n, Names σ R false n ∧ W.Enters σ n false false z

/-- n is the side of the central wall with the given colour: the mean of a blue side is 0 modulo 4 (p. 142, `I01.wallBlue`). -/
def IsRoot (σ : Slice) (blue : Bool) (n : ℕ) : Prop :=
  Met σ n ∧ (caller σ n).kind = 0 ∧ (S11.callerIndex n).1 = σ.1.2.2.1 ∧ ((∃ k : ℤ, (caller σ n).node.mean = 4 * k) ↔ blue = true)
def rootCaller (σ : Slice) (blue : Bool) : ℕ := sInf {n | IsRoot σ blue n}

/-- The visits of all addresses. The blue root has the address [], the red one [0]; both are touched at ρ and show the coin of the
central loop, which is read as the interior side of the blue root. -/
structure IsTour (D : Data) (V : S12.Address → Visit) : Prop where
  roots : ∀ b, IsRoot D.1 b (rootCaller D.1 b)
  blue : (V []).Enters D.1 (rootCaller D.1 true) true (caller D.1 (rootCaller D.1 true)).interiorSide D.2
  red : (V [0]).Enters D.1 (rootCaller D.1 false) true (caller D.1 (rootCaller D.1 true)).interiorSide D.2
  children : ∀ a i, ∃ j, (V a).Cut D.1 i j ∧ Child D.1 (V a) j (V (kid a i))

/-- D is the exploration which the input v shows. `core` (from the late descendants) and `placed` (the given cell) are both the closed cell of
the visit. The second clause is needed for test (A): `I01.viewOf` shows the given cells, and `PrimaryCellComparison` alone lets
them be too large. The construction has it (`P1637.Fits.cells`). -/
structure Realizes (v : Input) (D : Data) : Prop where
  real : D.1.1.2.1 = realField v
  central : ∃ w, S11.comparisonWalls D.1.1.1 D.1.1.2.2.1 = some w ∧ S10.WallParity false w ∧
    w.loop.trace = frame v.2.1.1.1 '' v.2.1.1.2.1.trace
  charts : ∀ n, Met D.1 n → S11.ValidQuantumChart depth (alone D.1).1 0 n
  tour : ∃ V, IsTour D V ∧ ∀ a, (∃ p, nodeAt v a = some p ∧ (V a).Shows D.1 a p) ∧
    core v a = closure ((quantum D.1 (V a).caller).embed '' (V a).part) ∧
    frame v.2.1.1.1 '' placed v a = closure ((quantum D.1 (V a).caller).embed '' (V a).part)

/-! The law. -/

def withBase (d : Base) : Slice := (d,fun _ => (0,fun _ => 0))

/-- Given the base: independent sources and target lists, uniform by length, and an independent root point, uniform by the length of
the central loop (measured on its blue side). -/
def freshLaw (d : Base) : Measure ((ℕ → S11.CallerEndpoints) × Sph) :=
  (Measure.infinitePi fun n => S11.callerEndpointLaw (alone (withBase d)).1 0 n).prod
    ((S11.seedLaw 0 (rim (withBase d) (rootCaller (withBase d) true))).map
      (quantum (withBase d) (rootCaller (withBase d) true)).embed)

/-- `S11.CallerBirthMarginal` for the callers which a tree can visit: the disk in the chart has a law of the class of the critical disk, and
the signed field in it is a fresh Gaussian field up to null sets. Without this the area and the length in `QuantumChart.disk` would
be free, and a chart could depend on the field so that the versions of S04 read a wrong length. -/
def BirthMarginal (P : Measure S11.ComparisonBase) (n : ℕ) : Prop :=
  let M := P.restrict {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}
  AEMeasurable (fun b => S11.callerMetadata depth b 0 n) M ∧ AEMeasurable (fun b => S11.unitScalar depth b 0 n) M ∧
  M.map (fun b => (S11.callerMetadata depth b 0 n,(b.quantum 0 n).disk)) ≪
    (M.map fun b => S11.callerMetadata depth b 0 n).bind (fun m => (S04.criticalDisk m.1).map fun d => (m,d)) ∧
  M.map (fun b => ((S11.callerMetadata depth b 0 n,b.quantum 0 n),S11.unitScalar depth b 0 n)) ≪
    (M.map fun b => (S11.callerMetadata depth b 0 n,b.quantum 0 n)).bind
      (fun x => (gffLaw dWin fun _ => x.1.2).map fun z => (x,z))

/-- **q draws the exploration of the input.**
`field`: given the whole marked sphere with central loop and height, the signed field J' is drawn like the added field J.
`charts`: the charts are ordinary charts of critical disks.
`root`: the number of the blue root caller is a random variable (almost everywhere measurable). Without this clause `fresh` would say nothing: in this
Mathlib the image of a measure under a map which is not measurable is one arbitrary Dirac mass.
`fresh`: given the marked sphere, the fields and the charts, sources, targets and root point are fresh.
`shown`: the tree and the places of the cells are those of the exploration. It is said for the joint law, not "for almost every v, for
almost every D": `Realizes` is not known to be a Borel set, and for other sets the second form is weaker. Whoever has input and data on a
standard Borel sample space gets it from there by `P192.ae_map_push`, without any measurability of `Realizes`. -/
structure IsExploration (q : Kernel Input Data) (Λ : Measure Input) : Prop where
  markov : IsMarkovKernel q
  field : (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2.1.1.1)) = Λ.bind fun v =>
    (I01.fieldCompanionKernel (framed v.2.1.1.1)).map fun w =>
      (v.2.1,(paintSample (frame v.2.1.1.1) v.2.1.1 w).1)
  charts : ∀ n, BirthMarginal ((Λ.bind q).map fun D => (alone D.1).1) n
  root : AEMeasurable (fun d : Base => rootCaller (withBase d) true) ((Λ.bind q).map fun D => D.1.1)
  fresh : (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2)) = ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)).bind fun e =>
    (freshLaw e.2).map fun s => (e.1,((e.2,s.1),s.2))
  shown : ∀ᵐ r ∂(Λ ⊗ₘ q), Realizes r.1 r.2

/-- **The clause.** The tree of the input is an exploration of its sphere, with fresh sources, targets and root point. -/
def HasExploration (Λ : Measure Input) : Prop := ∃ q, IsExploration q Λ

end CriticalFK.K13
