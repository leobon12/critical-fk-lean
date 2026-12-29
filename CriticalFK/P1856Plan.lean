import CriticalFK.P1856Moving

/-! P1856: PLAN of Lemma 7.20 for actual surfaces, in the text `P1856.MovingReadout`.

Idea. The raw block and its tapes, together with the places in the signature, say where every triangle of the block is drawn (`Locates`; the choice of
a finite list of places is a countable HINT h, which the reader sees in the limit). The finite reading Φ gets no scene, only the raw block. It takes ALL scenes
S' which have the same data and the same places (`Candidates`) and gives the least cost of the test among them, and a mark 1 if all of
them have nearly the same costs. The actual scene is a candidate, so the value is right where the mark is 1. That the mark is 1 is the geometry:
two candidates are glued in the same way near K (`Case.Exact`), and equal pictures have equal costs (`Transfers`).

Proved here: the union of the locators (`P1856Locate`), the costs of moved tests (`P1856Cost`), Φ, its measurability, that it depends only on the local type
(`P1856Reading`), the mark for equal pictures (`P1856Settle`), the two bounds (`P1856Squeeze`), that almost surely some test with every small buffer has the
mark (`P1856Finer`), the reader and its limit (`P1856Limit`, `P1856Moving`). Open: the ten pieces below. They do not use each other's proofs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01

/-- SCENES SETTLE. On a chart whose block protects Z the actual scene realizes the code, its tiles are small and it covers Z, for large sizes. `Secure` wants one
rectangle: take for A the readings r with s ∈ Protects (Borel in sphere, tree and marks: `P1621.protects_marks`, `P1821`, `P1823`, `P1824`, `P1621.PairReaders_of`; `Used` also asks
for `HasReservoir`, which the proofs do not use), O = everything. Then `Fit` is the finite chart event; `Fine`: `S12.L7_2_mesh_exact` with `gaugeMap` and the fixed map
`Case.move`, uniformly continuous; `Covers` is `BlockProtects` at stage j (`P556`, `P1625.moved_chart_places` for the moved set), true from some j on for almost every s, so
`P595.Stable.vanish` with measurability of the finite event (`P595.surface_stable`, `HasMeasurableCharts`). -/
def Gap1 : Prop := Base → ∀ C : Case, C.Settles

/-- PLACES IN A DISK. The triangles in the disk number e of the block (a terminal, or cut off by a step of a sweep) are found from the tape of this disk: the payload
has its trees (`diskFreshTree`, `diskQueryTree`), the signature the places of the callers below the entry (`RefineCode.inl`). See the hint: finitely many addresses
whose cells are small and cover the disk up to small cells. The rule: explore the raw filling with its tape and give every triangle the ball of its cell. Tools: `P1587.limitCells`,
`P1587Shown`, `P1587Schedule` (the same for a block which is one terminal), `P1825` with `P1878` to `P1882` (an entry and a payload question reach the same
limit node), `P1822`, `P965`, `P1469`; an entry which is not fresh through its question tree. -/
def Gap2 : Prop := Base → ∀ e, Locates fun _ => InDisk e

/-- PLACES ALONG SWEEPS AND RINGS. After the N(h) largest disks and their rings are taken away, every other triangle of the block lies in a short part of a sweep or
in a short slice of a central ring, a chunk or a whole ring. These parts are refined cells (`RefineCode.inr (k,s,t)`; for a whole ring by the new text `part`), so the signature
has their places. Hint: a subdivision by fractions with small places, except next to the large jumps; the raw words give time, jumps and lengths, the local type (`tables`) the side of a ring. Uses `SweepMesh`,
`EndMesh`, `RingMesh`, `SliceBalance`, `P1823.Gap5_of` (places of parts are read), `P1642`, `P1644` to `P1649`, and the payload labels 1, 2, 3 for step and size of the large jumps. Next to a
jump the parts on both sides shrink to points of the closure. -/
def Gap3 : Prop := Base → ∃ N : ℕ → ℕ, Locates fun h S i n => ∀ e < N h, ¬ InDisk e S i n ∧ ¬ OnRing e S i n

/-- PLACES ON THE RING OF A LARGE STEP. A step of a sweep which cuts off a large disk by a loop has a ring; its cell contains the disk, so its places are not in the list
of the parts. The disk inside is found by Gap2; the run word (`I01.runWord`; the raw word of a sweep has the side of the step) says which rim edge of the disk stands under which triangle of
the ring, and a triangle of the ring is near its rim edge up to a short slice (`RingMesh`, `SliceBalance`). For a step without a ring there is nothing to do (`facePanel` is empty). Rim edges
of a disk: `P1480Side`, `P1480Word`, `P660Darts`, `P1159.labels_ring`. -/
def Gap4 : Prop := Base → ∀ e, Locates fun _ => OnRing e

/-- RINGS DO NOT COLLAPSE. Far parts of one ring stay apart in the limit: the loops are parametrized by their length without a halt. TO BE INSTALLED as a clause of
`I01.ExplorationMesh`; then this is a projection of `IsSurface`. The paper uses it on p. 134 without proof. It is true for the
extraction which is built: the rim labels of the limit disk are injective (`S48.FanTheorem`, `S48.BoundaryNear`, `P660`, `P1480Limit`). About
20 lines then, and about 300 for the clause in the construction. -/
def Gap5 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ᵐ ω ∂x.primary.law, RingsApart x.primary ω

/-- MOST CONTACTS SEE A LARGE LOOP. Where two pieces of the block touch, at least one of the two triangles belongs to a loop with at least δ P triangles, except at ε P
places. A rim edge which is old at a later step was put there by a ring (then its loop is large, if the ring is large) or lies on the first rim (a ring or a central loop). The heights at
which the frontier was made by jumps smaller than δ have small total length: in the limit the excursions above the running infimum fill the heights (`P456Fill.Cov`); so a finite list of
large jumps covers them up to ε, and `ActualBlockLimits`/`S12.L7_2_joint_repaired` carry this to large sizes. Number of pieces: fixed by the code. -/
def Gap6 : Prop := Base → ∀ C : Case, C.Thin

/-- TWO CANDIDATES AGREE AT MOST PLACES. S is the actual scene, S' any scene with the same data and places. Inside a piece the gluing is in the raw word. A contact of two pieces
in S whose loop is large: the triangle of S' at the same place touches a triangle which is drawn near by, so on the same loop (two loops of S of size δ P have positive distance:
`SpatialComparison`, simple disjoint loops of `S02.CLE4SphereLaw`) and at nearly the same position on it (Gap5). The transport rows of the two scenes are equal (`Scene.data`), so on an
interval of positions with the same pair of pieces the shift is exactly the same; only at the ends of these intervals, in windows of size ε P, the partner can differ. The number of
intervals is fixed by the code. Contacts with two small loops: Gap6. Rows and slots: `P1629.rows_at`, `P1804`, `P1315Main.covered`. -/
def Gap7 : Prop := Base → Gap5 → Gap6 → ∀ C : Case, C.Window

/-- TWO CANDIDATES AGREE EVERYWHERE INSIDE. From windows to all places: an end of an interval of contacts near Z₁ is the end of a sweep or of a ring slice, or the slot of a bridge.
The first is a number of the raw word; the bridge has a row with consumer position 0 for its active slot and for its partner, and these rows are equal in S and S' (`Scene.data`). In which interface such
an end lies and in which cyclic order is the wiring of the local type (`blockWiring`: `tables`, `ends`; for normal codes one table: `P866.SameWalk`, `P1800.Gap4_of`, `P1804.side_same`). So a window in which
S and S' differ would have to contain an end which is not near Z, impossible for small η. Codes which are not normal: the side of a ring is read from the ports of its first slice or of the
whole ring (`P1800Side.ring_side`), else from the ports of the bridge or sweep which takes up its outer rim (`P1800Side.bridge_side`). Test first a code which keeps a slice of a ring but neither its first
slice nor such a piece. -/
def Gap8 : Prop := Base → Gap5 → (∀ C : Case, C.Window) → ∀ C : Case, C.Exact

/-- EQUAL PICTURES, EQUAL WALKS. Deterministic. The flags near Z correspond (`Scene.Alike`), so a walk of S whose drawing stays in the confinement is a walk of S' with the same number of edges, and
its points move by at most a multiple of δ: ports, confinement and subpaths with the larger buffer (`P1314Walk.walk_lift`, `P1315Main.covered`, `P704.fits_accepts` for the bookkeeping). The clause `loops` (a closed walk
separates a point of A from a point of B, both maybe far from Z): the gluing gives a homeomorphism φ of a neighbourhood of the trace, close to the identity. If a is at distance ≥ κ'δ from the
trace, use the logarithm criterion of Eilenberg (`IGBlueprint.Lib.N28_2.BaseTop.same_comp_of_log`, `N28_1Fin.lift_eq_of_unsep`, `N11_4Tgk.sep_log`); if a is nearer, take φ(a), and the first point at this distance
on a path from a in its component; a component inside the neighbourhood goes to a component. -/
def Gap9 : Prop := Transfers false

/-- EQUAL PICTURES, EQUAL EXTREMAL LENGTH. Deterministic. Extremal length is read from the glued triangles alone, whatever the rest of the sphere is: `P1315Value.value_eq` for two scenes with the same flags near
the confinement (`P1315Flags`, `P1315Sim`, `P1315Conf`, `P1315Decode`; there the second complex is a cleaned copy, here it is S'). The families: a curve of S accepted with buffer k goes to a
curve of S' accepted with buffer k', since every point moves by at most a multiple of δ (`P704.fits_accepts`); `Accepts` has no clause on loops. `P1315.Gap5For`, `buffered_eq` for the coordinate of a scene. -/
def Gap10 : Prop := Transfers true

/-- **Lemma 7.20 for actual surfaces, repaired text, from the ten pieces.** -/
theorem moving_plan (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P1856.Gap1) (g2 : CriticalFK.P1856.Gap2) (g3 : CriticalFK.P1856.Gap3) (g4 : CriticalFK.P1856.Gap4)
    (g5 : CriticalFK.P1856.Gap5) (g6 : CriticalFK.P1856.Gap6) (g7 : CriticalFK.P1856.Gap7) (g8 : CriticalFK.P1856.Gap8)
    (g9 : CriticalFK.P1856.Gap9) (g10 : CriticalFK.P1856.Gap10) : CriticalFK.P1856.MovingReadout := by
  have hB : Base := ⟨h1, h2, h3, h4, h5⟩
  exact moving_of (locates_all (g2 hB) (g3 hB) (g4 hB)) (g1 hB) (g8 hB g5 (g7 hB g5 g6)) fun e => by
    cases e
    · exact g9
    · exact g10

/-- `I01.L7_20_readout_actual` with the repaired definitions. -/
theorem readout_plan (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P1856.Gap1) (g2 : CriticalFK.P1856.Gap2) (g3 : CriticalFK.P1856.Gap3) (g4 : CriticalFK.P1856.Gap4)
    (g5 : CriticalFK.P1856.Gap5) (g6 : CriticalFK.P1856.Gap6) (g7 : CriticalFK.P1856.Gap7) (g8 : CriticalFK.P1856.Gap8)
    (g9 : CriticalFK.P1856.Gap9) (g10 : CriticalFK.P1856.Gap10) : CriticalFK.P1856.L7_20_readout_actual :=
  L7_20_readout_of (moving_plan h1 h2 h3 h4 h5 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10)

end CriticalFK.P1856
#print axioms CriticalFK.P1856.moving_plan
