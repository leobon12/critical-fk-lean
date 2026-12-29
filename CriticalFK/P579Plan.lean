import CriticalFK.P579PlanCarried

/-! P579, plan for Lemma 10.16: ten independent pieces.
Ordinary half: GapLaw, GapPorts, GapMain, GapHelper, GapCorridor, GapCut.
Transfer half: GapPlain, GapHelped, GapTransfer. GapDrawing is a premise of four of them. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P579
open I01

/-- Law of the ordinary sample against a paired sphere. Given its perimeter the
blue disk of `ordinaryLaw` is a critical disk, weighted by the event that two area marks are
separated; its perimeter density is positive on every interval of order `P`. So the density of
`targetedMain` is at most a constant times the inverse probability of the separation given the
disk; this probability is small only on an event of small probability (area tightness), which gives
`η`. The kernel `targetedInner` is the same on both sides. For a red rim take the red disk of the
same loop (same weights; the two perimeters of a long loop are close). The first clause is Fubini, the second
transports the disk: its darts give the chart `h` flag by flag.
Use: `S03` pairing law and `palmWeight`, `JoinedDiskRealization`, `P490Cap`, `P490Flag`. -/
def GapLaw : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid →
    (∀ (r P : ℝ) (S : Set PalmSample), pairedLaw red e δ r P (Prod.fst ⁻¹' S) ≤
      ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) S) ∧
    (∀ᶠ r : ℝ in atTop, pairedLaw red e δ r (unitPerimeter r)
      {w | ¬ ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h} = 0) ∧
    ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0, ∀ᶠ r : ℝ in atTop, ∀ S : Set TargetedSample,
      targetedLaw e δ r (unitPerimeter r) S ≤
        C * pairedLaw red e δ r (unitPerimeter r) (Prod.snd ⁻¹' S) + η

/-- Open ports and small mesh for ONE ordinary sphere in its uniformized chart.
In a fixed connected open region without the three marks a primal path between two fixed ports
costs at most a constant times `A j`, up to small probability: otherwise take a subsequence along
which the ordinary samples converge and use the upper comparison of the primal costs
(`S17.UpperAt` in `I01.L9_8`, `I01.OrdinaryExtractionExists`, `I01.P9_7`, `I01.P9_9`) along a
curve in the region. The mesh is the convergence of the embedded flags to a homeomorphic limit. -/
def GapPorts : Prop :=
  (∀ u : PortRegion, u.Valid → ∀ η : ℝ≥0, 0 < η → ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ j : ℕ in atTop,
    ordinaryLaw ((2:ℝ)^j) {z | ¬ Port z u (b * A j)} ≤ η) ∧
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0, 0 < η → ∀ᶠ j : ℕ in atTop,
    ordinaryLaw ((2:ℝ)^j) {z | ¬ Mesh z ε} ≤ η

/-- Every represented run of steps can be drawn in the map. Induction on the
list: `Splits` gives the two embedded children (`P506.BridgeSplitting`, `P506.RingSplitting`),
`P506.SplitInheritance` the next `DiskGeometry` and the inclusions of the cells; the flags of a
polygon are those of the child, of the next polygon and the exposed ones. A slot which is not
consumed keeps its edge: read the shift of the slot numbers off `BridgeAssembly`, `FaceAssembly`,
`ringRoot`. What was cut off meets the next polygon at its rim only.
Files: `P506Selectors`, `P490Bridge`, `P490Ring`, `P490Face`, `P1283*`, `P1284*`. -/
def GapDrawing : Prop := Drawing

/-- Main exploration, near against far. For buffered regular samples the tip
piece of the inner time block stays at a positive distance from the pieces outside the outer cuts,
and it meets the offspring disk in use only close to the label. By contradiction along a
subsequence: in the limit the explored pieces are given by a simple-loop exploration, two time
intervals whose labels are separated by the regular record have disjoint closed pieces, and a
contact between them is a pinch with equal labels. `N`, `F` add the few triangles at a pinch.
`Unpinched` (red rim only): `N` and `F` have positive diameter, and the limit is a closed disk, so no
rim point has both on different sides.
Use: `S09.P5_16`, `S09.P5_17`, `S09.P5_18`, `S09.L5_14`, `S20.L10_11`, `ST4.T1_1`, files `S48*`. -/
def GapMain : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign),
  e.Valid d → δ.Valid → TightGood red e δ fun r P y J h => MainGood red e r P y J h

/-- Inner exploration, near against far. The same inside the offspring disk in
use, which is given its boundary a fresh critical disk explored from an own uniform source; the
buffers put the source within `v P / 10` of the label, and the regular record keeps the target ten
bands away. The disk itself is a closed disk in the limit, so points outside of it which are close
to `N` are close to the arc at the label.
Use: `S08.P5_9`, `S08.L5_10`, `S09.P5_18`, `S20.L10_11`, `FiniteFanRealization`, files `S48*`. -/
def GapHelper : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign),
  e.Valid d → e.hasHelper = true → δ.Valid →
    TightGood red e δ fun r P y J h => HelperGood red e r P y J h

/-- A finite stock of corridors on the sphere. Take a fine
rational square grid in the plane with a square around infinity, and as regions the thin
rectangles around its edges, moved off the three marks; the ports are the two end squares, so
curves in crossing rectangles meet. If `N` and `F` are connected at distance `ε`, the grid squares
near `N` have a boundary cycle which separates them; keep its rectangles. The union of the curves
contains a closed curve around `N`, which a connected set from `N` to `F` must meet.
Use: `P481Cap`, planar separation lemmas in the libraries (`Janiszewski`), crossing of rectangles. -/
def GapCorridor : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ U : Finset PortRegion,
  (∀ u ∈ U, u.Valid) ∧ ∀ N F : Set ST1.Sphere, IsConnected N → IsConnected F →
    (∀ x ∈ N, ∀ x' ∈ F, ε ≤ dist x x') → ∃ L ⊆ U,
      (∀ u ∈ L, ∀ x ∈ u.1, ∀ x' ∈ N ∪ F, δ ≤ dist x x') ∧
      ∀ c : PortRegion → C(unitInterval, ST1.Sphere),
        (∀ u ∈ L, c u 0 ∈ u.2.1 ∧ c u 1 ∈ u.2.2 ∧ range (c u) ⊆ u.1) →
        ∀ S : Set ST1.Sphere, IsPreconnected S → (S ∩ N).Nonempty → (S ∩ F).Nonempty →
          (S ∩ ⋃ u ∈ L, range (c u)).Nonempty

/-- From a separating set of primal edges to a candidate of the enumeration. The disk is a simply connected union of closed flags and edges, so one connected
component of the set separates, and a minimal part of it is a simple cycle or a simple path
between two rim vertices, closed by a cap through the outer face. At a pinch of the rim take one
rim edge there: hence `max 1` and one star. For a red rim the path runs between two middles of rim
sides; its first and last step are halves of edges and count as whole ones. A red bridge is crossed
by no primal edge of the disk, hence `Unpinched`: a component with an edge separates. If the exterior belongs to the far set, no rim vertex
occurs and it is a cycle. Encode cap and side point by rational points of flags.
Use: `JoinedDiskRealization`, `P481Cap`, `P490Cap`, `P490Flag`, `I01DefsSegments`. -/
def GapCut : Prop := ∀ (red : Bool) (T : S08.Filling) (J : JoinedDisk T.1 T.2), Coloured.ExactAt red J →
  ∀ (N F G V : Set (JSphere J)) (w : Finset (ST1.Dart (ST4.size J.index))),
    IsConnected N → N ⊆ (Coloured.interiorAt red J).cell → IsConnected F → F ⊆ (Coloured.interiorAt red J).cell →
    Unpinched red (Coloured.interiorAt red J) N F →
    (G = ∅ ∨ G = closure (Coloured.interiorAt red J).cellᶜ ∧ G ∩ (Coloured.interiorAt red J).cell ⊆ F) →
    (∀ q ∈ w, part (JMap J) red q ⊆ (Coloured.interiorAt red J).cell) → V ⊆ rimVertices red (Coloured.interiorAt red J) →
    Disjoint (starHull (Coloured.interiorAt red J) (edgesIn (Coloured.interiorAt red J) w ∪ V)) (N ∪ F) →
    (∀ S : Set (JSphere J), IsPreconnected S → S ⊆ (Coloured.interiorAt red J).cell → (S ∩ N).Nonempty →
      (S ∩ F).Nonempty → (S ∩ (edgesIn (Coloured.interiorAt red J) w ∪ V)).Nonempty) →
    ∃ j : ℕ, let g := Coloured.geometryOf J red 1 (fun _ => false)
      let q := g.candidates j
      S19.ValidSeparator g q ∧ S19.separatorCost q ≤ max 1 (w.card : ℝ) ∧
      J.place '' N ⊆ q.side ∧ Disjoint (J.place '' (F ∪ G)) (closure q.side) ∧
      J.place ⁻¹' q.realTrace ⊆ starHull (Coloured.interiorAt red J) (edgesIn (Coloured.interiorAt red J) w ∪ V)

/-- Names and completions without a helper: kinds none and initial wall.
Names: only `Listed` and injectivity are asked, so `N.slots R j i` may be all numbers below a bound
for the number of retained darts (a function of `R`), and `x` any injection; the work is `Carried`.
Two retained flags touch in a completion as in the ordinary sample: contacts go through slots
which carry the same label, the buffers `v P / 5` keep the omitted inner data inside the bands of
width `2 v P`, and the outer clearance keeps the omitted outer data away. For an initial wall the
window of rim slots is given by the labels within `D P`. Use: `GapDrawing` for both samples,
`P580Transfer`, `P580Read`, `P508Placement`, `P508Transport`, `S20.U10_3_scales`, `DiskEncoding`. -/
def GapPlain : Prop := Drawing → CarriedFor false

/-- Names and completions with a helper: positive and negative transfer.
As in `GapPlain` (same remark on names), with the helper block inside the offspring disk in use and, for a ring, the two
retained chunks of the seam, where the triangles between outer and inner slot are read from the
runs. The step of that disk is no retained step: its tip path is a shortest one, it stays at the
pinch and goes into `F`. Every omitted ring triangle has a corner with a label of the near band.
Use: `GapDrawing` for both samples, `P580Helper`, `P580Read`, `P508*`, `S21.U11_1_Consumption`,
`S20.U10_3_scales`, `S03.E3_3`. -/
def GapHelped : Prop := Drawing → CarriedFor true

/-- A protected separator is a certificate in every carried completion. Chain of stars: a set of three stars which joins near and far meets the path. The
path consists of quiet edges (red rim: with a half edge at each end); its names are the certificate, without rotations and pairings. In a
completion the images of the edges, with the cap at the same corners of the rim, bound a side: `N`
with the images of the retained points inside, and `F` with those outside, are disjoint, open and
closed off the curve, and cover the disk. So the tip has the same side at the times of the blocks,
and the lists of sides, without repetitions, start with `false` and end with `true`.
Use: `P481Cap`, `P490Flag`, `P580Component` (`odd_iff`, `destutter_ends`), `P580Transfer`. -/
def GapTransfer : Prop := ∀ (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample)
  (J : JoinedDisk y.main.1 y.main.2) (budget : ℝ), Coloured.joinedAt red y.main.2 = some J →
  ProtectedSeparator red e r P y 3 budget →
    Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J) ∧
    (TipEnds red e r P y J → ∀ (R : PassageRecord) (x : ST1.Dart (ST4.size J.index) → ℕ),
      InjOn x (quietDartsY red e r P y J) → (∀ q ∈ quietDartsY red e r P y J, Listed R (x q)) →
      ∃ C : S20.SeparatorCertificate, S20.EncodedBy R C ∧ C.Odd ∧ C.cost ≤ budget ∧
        C.edges.length = C.pathOrder.length - 1 ∧
        ∀ (d : ℕ) (a : Fin d) (z : BalancedCompletion red d) φ σ N F,
          Carried red e r P y J a z φ σ N F → ∃ j, CertificateMatches a C z e r j)

end CriticalFK.P579
