import CriticalFK.ST4Finite
import CriticalFK.I01DefsJoinedDisk
import CriticalFK.I01DefsWalks
import CriticalFK.S19DefsCircuits

/-! Countable polygonal readers in the ORIGINAL flag triangulation. These
serve both chronological tips and root-face caps. Arbitrary continuous curves
are not used as an uncountable candidate enumeration. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

abbrev RationalTriangle := ℚ × ℚ
abbrev FlagLine := ℕ × RationalTriangle × RationalTriangle
abbrev PolygonalCode := List FlagLine

def triangleFrom (q : ℝ × ℝ) : ST1.Triangle :=
  if h : q ∈ ST1.triangleSet then ⟨q,h⟩ else ST1.triangleCorner 0

def lineTriangle (a b : RationalTriangle) (t : ℝ) : ST1.Triangle :=
  let u := max 0 (min 1 t)
  triangleFrom ((1-u)*(a.1:ℝ)+u*(b.1:ℝ), (1-u)*(a.2:ℝ)+u*(b.2:ℝ))

def numberedFlag (n j : ℕ) : ST1.Flag (ST4.size n) :=
  (dartOf n (j / 4, j / 2 % 2 = 1), j % 2 = 1)

def flagLinePoint {n : ℕ} (s : ST1.Sample (ST4.size n))
    (a : FlagLine) (t : ℝ) : ST1.Sphere :=
  ST4.uniformization (ST1.representative s.1).1 s.2
    (ST1.flagInclusion (ST1.representative s.1).1.val
      (numberedFlag n a.1) (lineTriangle a.2.1 a.2.2 t))

def polygonalPoint {n : ℕ} (s : ST1.Sample (ST4.size n))
    (base : ST1.Sphere) (w : PolygonalCode) (t : ℝ) : ST1.Sphere :=
  if w = [] then base else
    let u := max 0 (min 1 t) * w.length
    let i := min ⌊u⌋₊ (w.length-1)
    flagLinePoint s (w[i]?.getD (0,(0,0),(0,0))) (u-i)

def polygonalCurve {n : ℕ} (s : ST1.Sample (ST4.size n))
    (base : ST1.Sphere) (w : PolygonalCode) : C(unitInterval, ST1.Sphere) :=
  if h : Continuous (fun t : unitInterval => polygonalPoint s base w t)
  then ⟨_,h⟩ else ContinuousMap.const _ base

def PolygonalCode.Valid {n : ℕ} (w : PolygonalCode)
    (s : ST1.Sample (ST4.size n)) : Prop :=
  (∀ a ∈ w, a.1 < 4*(n+1) ∧
    (0 ≤ a.2.1.1 ∧ 0 ≤ a.2.1.2 ∧ a.2.1.1+a.2.1.2 ≤ 1) ∧
    (0 ≤ a.2.2.1 ∧ 0 ≤ a.2.2.2 ∧ a.2.2.1+a.2.2.2 ≤ 1)) ∧
  ∀ i, i+1 < w.length →
    flagLinePoint s (w[i]?.getD (0,(0,0),(0,0))) 1 =
      flagLinePoint s (w[i+1]?.getD (0,(0,0),(0,0))) 0

/-- Vertex occurrences retain an outgoing original dart. A midpoint is a
boundary port, so red-root crosspaths can use their actual half edges. -/
def siteDart (n j : ℕ) : ST1.Dart (ST4.size n) :=
  dartOf n (j / 4, j / 2 % 2 = 1)

def siteMidpoint (j : ℕ) : Bool := j % 2 = 1

def sitePoint {n : ℕ} (s : ST1.Sample (ST4.size n)) (j : ℕ) : ST1.Sphere :=
  ST4.uniformization (ST1.representative s.1).1 s.2
    (ST1.flagInclusion (ST1.representative s.1).1.val (siteDart n j, false)
      (ST1.triangleCorner (if siteMidpoint j then 1 else 0)))

def siteOrigin {n : ℕ} (s : ST1.Sample (ST4.size n)) (j : ℕ) :=
  (ST1.vertexGraph (ST1.representative s.1).1.val).connectedComponentMk (siteDart n j)

/-- A port (site in the middle of an edge) carries the dart of its half edge AT THE VERTEX, at both
ends of a path; the dart of a vertex site is the edge by which the path leaves it. -/
def siteAdjacent {n : ℕ} (s : ST1.Sample (ST4.size n)) (u v : ℕ) : Prop :=
  u < 4*(n+1) ∧ v < 4*(n+1) ∧
  if siteMidpoint u then !siteMidpoint v ∧ siteOrigin s u = siteOrigin s v
  else if siteMidpoint v then siteDart n u = siteDart n v
  else (ST1.vertexGraph (ST1.representative s.1).1.val).connectedComponentMk
    (ST1.edgeFlip (ST4.size n) (siteDart n u)) = siteOrigin s v

def siteEdgeTrace {n : ℕ} (s : ST1.Sample (ST4.size n)) (u v : ℕ) : Set ST1.Sphere :=
  if siteMidpoint u then range (S19.halfEdgePoint s (siteDart n u))
  else if siteMidpoint v then range (S19.halfEdgePoint s (siteDart n u))
  else S19.edgeTrace s (siteDart n u)

def siteDistance {n : ℕ} (s : ST1.Sample (ST4.size n)) (u v : ℕ) : ℝ :=
  ST1.graphDistance (ST1.representative s.1).1.val (siteOrigin s u) (siteOrigin s v)

def EmbeddedDisk.tip {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :
    ST1.FlagSphere M.1.val :=
  ((S03.boundaryDart D.filling.2 0).map (sideOrigin M ∘ D.dart)).getD D.point

/-- Only newly exposed flag faces, the active edge and the next active edge. Subtracting
child interiors would wrongly retain every unchanged child-boundary edge. The next edge
belongs to the next step anyway; after a right bridge or a right ring the new tip can lie
on it and on nothing else of this region (I03, 2; P506; P508). -/
def advanceRegion {n : ℕ+} {M : ST1.Decorated n} (c : F14.DiskCode)
    (T : EmbeddedDisk M) : Set (ST1.FlagSphere M.1.val) :=
  match embeddedSplit c T with
  | none => {T.tip}
  | some q =>
      (⋃ t ∈ T.flags \ (q.1.flags ∪ q.2.flags),
        Set.range (ST1.flagInclusion M.1.val t)) ∪
      ((S03.boundaryDart T.filling.2 0).map (fun a => tutteSideTrace M (T.dart a))).getD
        {T.tip} ∪
      ((retainedEmbedding c T).bind fun U =>
        (S03.boundaryDart U.filling.2 0).map (fun a => tutteSideTrace M (U.dart a))).getD ∅

def DrawsAdvance {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (c : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (w : PolygonalCode) : Prop :=
  w.Valid J.sample ∧
  polygonalPoint J.sample (J.place T.tip) w 0 = J.place T.tip ∧
  polygonalPoint J.sample (J.place T.tip) w 1 = J.place U.tip ∧
  range (fun t : unitInterval => polygonalPoint J.sample (J.place T.tip) w t) ⊆
    J.place '' advanceRegion c T

/-- Shortest finite flag-line realization, then least code. Selection is purely
geometric and does not test any good-time, cost or probability conclusion. -/
def advanceCode {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (c : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative J.sample.1)) : PolygonalCode :=
  if h : ∃ l, ∃ w : PolygonalCode, w.length = l ∧ DrawsAdvance J c T U w then
    let l := Nat.find h
    if he : ∃ k, ∃ w : PolygonalCode, Encodable.decode k = some w ∧
        w.length = l ∧ DrawsAdvance J c T U w then
      (Encodable.decode (α := PolygonalCode) (Nat.find he)).getD []
    else []
  else []

theorem polygonalPoint_empty {n : ℕ} (s : ST1.Sample (ST4.size n))
    (b : ST1.Sphere) (t : ℝ) : polygonalPoint s b [] t = b := by
  simp [polygonalPoint]

theorem siteDistance_self {n : ℕ} (s : ST1.Sample (ST4.size n)) (j : ℕ) :
    siteDistance s j j = 0 := by
  simp [siteDistance, ST1.graphDistance]

end CriticalFK.I01
