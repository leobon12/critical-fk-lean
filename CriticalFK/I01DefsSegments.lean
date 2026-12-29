import CriticalFK.ST4Finite
import CriticalFK.I01DefsPolygonal
import CriticalFK.I01DefsCommon
import CriticalFK.S19DefsExperiments

/-! Actual balanced-segment geometry and a countable separator enumeration.
The cap is read in the joined sphere. Real portions retain original primal
edge occurrences; cap arcs never enter the graph distance or the cost. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

def segmentPoint {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (coins : ℕ → Bool) (t : ℝ) : ST1.Sphere :=
  let states := joinedSegment J coins
  let u := max 0 (min ((states.length-1 : ℕ) : ℝ) t)
  let i := min ⌊u⌋₊ (states.length-2)
  let T := states[i]?.getD J.interior
  let U := states[i+1]?.getD T
  polygonalPoint J.sample (J.place T.tip)
    (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U) (u-i)

def segmentCurve {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (coins : ℕ → Bool) : C(ℝ, ST1.Sphere) :=
  if h : Continuous (segmentPoint J coins) then ⟨_,h⟩
  else ContinuousMap.const _ (J.place J.interior.tip)

def blueRepresentative {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : ST1.Sphere) : ℕ :=
  let isFlag := fun j => j < 4*(n+1) ∧ z ∈ range (fun q : ST1.Triangle =>
    ST4.uniformization (ST1.representative s.1).1 s.2
      (ST1.flagInclusion (ST1.representative s.1).1.val (numberedFlag n j) q))
  let j := if h : ∃ j, isFlag j then Nat.find h else 0
  4 * (numberedFlag n j).1.1.val + 2 * (if (numberedFlag n j).1.2 then 1 else 0)

/-- Lists of actual primal sites, a whole polygonal boundary, a rational
point selecting its open side, and the two occurrence germs of a cap. -/
abbrev SeparatorCode := List ℕ × PolygonalCode × (ℕ × RationalTriangle) ×
  Bool × (Bool × ℕ) × (Bool × ℕ)

def separatorCode (j : ℕ) : SeparatorCode :=
  (Encodable.decode j).getD ([], [], (0,(0,0)), true, (false,0), (false,0))

def candidateRealTrace {n : ℕ} (s : ST1.Sample (ST4.size n))
    (vs : List ℕ) : Set ST1.Sphere :=
  ⋃ i : Fin (vs.length-1),
    ⋃ (u : ℕ) (_ : vs[i.val]? = some u),
    ⋃ (v : ℕ) (_ : vs[i.val+1]? = some v), siteEdgeTrace s u v

def separatorCandidate {n : ℕ} (s : ST1.Sample (ST4.size n)) (j : ℕ) :
    S19.SeparatorData ST1.Sphere ℕ :=
  let q := separatorCode j
  let γ := polygonalCurve s ST1.sphereZero q.2.1
  let real := candidateRealTrace s q.1
  let point := flagLinePoint s (q.2.2.1.1, q.2.2.1.2, q.2.2.1.2) 0
  { vertices := q.1
    boundary := γ
    realTrace := real
    capTrace := if q.2.2.2.1 then ∅ else range γ \ real
    side := connectedComponentIn (range γ)ᶜ point
    capEnds := (⟨if q.2.2.2.2.1.1 then .right else .left, q.2.2.2.2.1.2⟩,
      ⟨if q.2.2.2.2.2.1 then .right else .left, q.2.2.2.2.2.2⟩)
    circuit := q.2.2.2.1 }

def joinedGeometry {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (coins : ℕ → Bool) : S19.SegmentGeometry ST1.Sphere ℕ where
  trajectory := segmentCurve J coins
  blue t := blueRepresentative J.sample (segmentCurve J coins t)
  lifetime := ((S19.balancedSegment (diskCode D coins)).word.length : ℝ)
  physical := J.place '' J.interior.cell
  vertex := sitePoint J.sample
  adjacent := siteAdjacent J.sample
  edgeTrace := siteEdgeTrace J.sample
  distance := siteDistance J.sample
  candidates := separatorCandidate J.sample

def emptySeparator : S19.SeparatorData ST1.Sphere ℕ :=
  ⟨[], ContinuousMap.const _ ST1.sphereZero, ∅, ∅, ∅,
    (⟨.left,0⟩,⟨.left,0⟩),true⟩

def emptySegmentGeometry : S19.SegmentGeometry ST1.Sphere ℕ where
  trajectory := ContinuousMap.const _ ST1.sphereZero
  blue := fun _ => 0
  lifetime := 0
  physical := {ST1.sphereZero}
  vertex := fun _ => ST1.sphereZero
  adjacent := fun _ _ => False
  edgeTrace := fun _ _ => ∅
  distance := fun _ _ => 0
  candidates := fun _ => emptySeparator

def segmentGeometry (p : ℕ) (x : S03.Disk p × (ℕ → Bool)) :
    S19.SegmentGeometry ST1.Sphere ℕ :=
  match joinedDisk x.1 with
  | none => emptySegmentGeometry
  | some J => joinedGeometry J x.2

def segmentExperiment (ξ : ℝ) : S19.SegmentExperiment where
  realization := diskRealization
  geometry := segmentGeometry
  quantiles := A
  xi := ξ

theorem segmentExperiment_law (ξ : ℝ) (p : ℕ) :
    ((segmentExperiment ξ).realization p).law = diskLaw p := rfl

theorem segmentExperiment_quantiles (ξ : ℝ) :
    (segmentExperiment ξ).quantiles = A := rfl

theorem candidateRealTrace_exact {p : ℕ} {D : S03.Disk p}
    (J : JoinedDisk p D) (coins : ℕ → Bool) (j : ℕ) :
    ((joinedGeometry J coins).candidates j).realTrace =
      S19.realEdgeTrace (joinedGeometry J coins) ((joinedGeometry J coins).candidates j) := rfl

/-! ### The second colour
The same readers for a balanced disk with a boundary of either colour. `red = false` gives the
definitions above, by `rfl`. For a red boundary the cap point is blue, and two readers are new:
* `blue t` is the RED corner of the least flag at the trajectory (never the cap point);
* `distance` is the cheapest chain of corners, where a primal edge with no end at the cap costs 1
  (open or CLOSED: a closed edge is no edge of the triangulation), another edge of the triangulation
  OF THE DISK costs `ell`, and every other jump costs more than any path of the disk. -/
namespace Coloured

/-- `JoinedDisk.Exact` with the anchor bit as a parameter: `true` gives the map with the
two colours exchanged, so that the boundary of `D` is red and the cap point is blue. -/
def ExactAt {p : ℕ} {D : S03.Disk p} (red : Bool) (J : JoinedDisk p D) : Prop :=
  J.anchor.2 = red ∧
  (∀ a, J.darts (S03.tutteFlip (ST1.representative J.sample.1) a) =
    S03.ringFlip D S03.pointDisk (J.darts a)) ∧
  (∀ a, J.darts (S03.tutteNext (ST1.representative J.sample.1) a) =
    S03.ringNext (capWord p) D S03.pointDisk (J.darts a)) ∧
  (∀ a, (∃ t, a = Sum.inl t) ↔ S03.ringCrossed D S03.pointDisk (J.darts a)) ∧
  ∃ i : Fin (p+0), i.val = 0 ∧ J.darts (.inl J.anchor) = .inr (i,true)

def joinedAt {p : ℕ} (red : Bool) (D : S03.Disk p) : Option (JoinedDisk p D) :=
  if h : ∃ J : JoinedDisk p D, ExactAt red J then some h.choose else none

def interiorAt {p : ℕ} {D : S03.Disk p} (red : Bool) (J : JoinedDisk p D) :
    EmbeddedDisk (ST1.representative J.sample.1) := { J.interior with blue := !red }

def segmentAt {p : ℕ} {D : S03.Disk p} (red : Bool) (J : JoinedDisk p D) (coins : ℕ → Bool) :=
  embeddedSegment p (F14.segmentBudget p) (diskCode D coins) (interiorAt red J)

def pointAt {p : ℕ} {D : S03.Disk p} (red : Bool) (J : JoinedDisk p D)
    (coins : ℕ → Bool) (t : ℝ) : ST1.Sphere :=
  let states := segmentAt red J coins
  let u := max 0 (min ((states.length-1 : ℕ) : ℝ) t)
  let i := min ⌊u⌋₊ (states.length-2)
  let T := states[i]?.getD (interiorAt red J)
  let U := states[i+1]?.getD T
  polygonalPoint J.sample (J.place T.tip)
    (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U) (u-i)

def curveAt {p : ℕ} {D : S03.Disk p} (red : Bool) (J : JoinedDisk p D)
    (coins : ℕ → Bool) : C(ℝ, ST1.Sphere) :=
  if h : Continuous (pointAt red J coins) then ⟨_,h⟩
  else ContinuousMap.const _ (J.place (interiorAt red J).tip)

section Chains
variable {X : Type*}

def chainCost (c : X → X → ℝ) : X → List X → X → ℝ
  | x, [], y => c x y
  | x, a :: l, y => c x a + chainCost c a l y

def chainDist (c : X → X → ℝ) (x y : X) : ℝ := ⨅ l : List X, chainCost c x l y

end Chains

/-! ### Corners of the joined sphere -/
section Red
variable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)

abbrev Corner := ST1.FlagSphere (ST1.representative J.sample.1).1.val

/-- The primal vertex of a dart. -/
def bluePoint {n : ℕ+} (M : ST1.Decorated n) (d : ST1.Dart n) : ST1.FlagSphere M.1.val :=
  ST1.flagInclusion M.1.val (d, false) (ST1.triangleCorner 0)

/-- The blue end of the ring links: for `ExactAt true J` this is the cap point. -/
def capPoint : Corner J := bluePoint (ST1.representative J.sample.1) J.anchor.1

/-- A primal edge, open or closed, which does not end at the cap point. -/
def PrimalStep (x y : Corner J) : Prop := ∃ d : ST1.Dart (ST4.size J.index),
  x = bluePoint _ d ∧ y = bluePoint _ (ST1.edgeFlip _ d) ∧ x ≠ capPoint J ∧ y ≠ capPoint J

/-- The two ends of an edge of the triangulation of the disk itself, without the ring. -/
def DiskStep (x y : Corner J) : Prop := ∃ a : S03.DiskDart D,
  x = sideOrigin _ (J.interior.dart a) ∧ y = sideOrigin _ (S03.tutteFlip _ (J.interior.dart a))

/-- Cost of a jump: more than any path without repetition in the disk. -/
def jumpCost (ell : ℝ) : ℝ := 4 * (J.index + 1) * max 1 ell

def stepCost (ell : ℝ) (x y : Corner J) : ℝ :=
  if x = y then 0 else if PrimalStep J x y then 1
  else if DiskStep J x y ∨ DiskStep J y x then max 1 ell else jumpCost J ell

/-- Codes below `4(n+1)` are the present site codes, read as primal vertices; a code
`4(n+1)+j` is the red corner of the flag with the number `j`. -/
def cornerOf {n : ℕ} (s : ST1.Sample (ST4.size n)) (j : ℕ) :
    ST1.FlagSphere (ST1.representative s.1).1.val :=
  if j < 4*(n+1) then bluePoint _ (siteDart n j)
  else ST1.flagInclusion _ (numberedFlag n (j - 4*(n+1))) (ST1.triangleCorner 2)

/-- The least flag at a point, as in `blueRepresentative`. -/
def leastFlag {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : ST1.Sphere) : ℕ :=
  let isFlag := fun j => j < 4*(n+1) ∧ z ∈ range (fun q : ST1.Triangle =>
    ST4.uniformization (ST1.representative s.1).1 s.2
      (ST1.flagInclusion (ST1.representative s.1).1.val (numberedFlag n j) q))
  if h : ∃ j, isFlag j then Nat.find h else 0

def redRepresentative {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : ST1.Sphere) : ℕ :=
  4*(n+1) + leastFlag s z

/-- Distance of a disk with red boundary. -/
def redDistance (ell : ℝ) (u v : ℕ) : ℝ :=
  chainDist (stepCost J ell) (cornerOf J.sample u) (cornerOf J.sample v)

/-! ### The drawing for both colours -/

def geometryOf (red : Bool) (ell : ℝ) (coins : ℕ → Bool) : S19.SegmentGeometry ST1.Sphere ℕ where
  trajectory := curveAt red J coins
  blue t := bif red then redRepresentative J.sample (curveAt red J coins t)
    else blueRepresentative J.sample (curveAt red J coins t)
  lifetime := ((S19.balancedSegment (diskCode D coins)).word.length : ℝ)
  physical := J.place '' (interiorAt red J).cell
  vertex := sitePoint J.sample
  adjacent := siteAdjacent J.sample
  edgeTrace := siteEdgeTrace J.sample
  distance := bif red then redDistance J ell else siteDistance J.sample
  candidates := separatorCandidate J.sample

end Red

/-- **The drawing of a balanced disk**: `red` is the colour of its boundary, `ell` the price of an
edge of the triangulation which is no primal edge (read by `distance` of a red disk only). -/
def drawing (red : Bool) (ell : ℝ) (p : ℕ) (x : S03.Disk p × (ℕ → Bool)) :
    S19.SegmentGeometry ST1.Sphere ℕ :=
  match joinedAt red x.1 with
  | none => emptySegmentGeometry
  | some J => geometryOf J red ell x.2

def colouredExperiment (red : Bool) (ell ξ : ℝ) : S19.SegmentExperiment where
  realization := diskRealization
  geometry := drawing red ell
  quantiles := A
  xi := ξ

end Coloured

end CriticalFK.I01
