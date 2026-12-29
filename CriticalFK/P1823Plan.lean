import CriticalFK.P1621Plan
import CriticalFK.P1823Read

/-! P1823: PLAN for `P1621.Gap5` (`PairParts`): places of the parts of the pieces between two rational fractions.

The limit of the finite parts is one of the sets `shapeSet` of `P1823Defs`: empty, a window, a germ or an arc. They are made of the loops of the
marked sphere, found in the tree by the area; so nothing is asked of the limit cells, which are not in the view. Proved here and in
`P1823Read`: the places of these sets are a Borel function of view and shape; the seven pieces give `P1621.Gap5`.

* Gap1, Gap2: the loops of the sphere are the loops around the disks of the tree.
* Gap3, Gap4, Gap5: the shape of a part is a Borel function of the view, the same for two surfaces.
* Gap6, Gap7: the limit of a part is the set of its shape. Here no two surfaces, no reading and no chart occur. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1823
open I01 P701 P1621
open P591 (placesOf)

/-- Different loops of the critical sphere have different areas, on every choice of sides, and loops have area zero. Idea: only
continuum. The collection has countably many loops, and `sphereLoops` is the product of `Pcrit` and `cle4Law`, so fix two different simple loops
with traces of dimension below 2 and ask for the state. Loops are null: `P189`, `P13`, S02/S08 on the area of the critical measure (as
in `P1655Loops`). Different areas: two sides of different loops differ by an open set or by the complement of one, so move the field by a smooth bump
in an open set which lies in one of the two sides only (absolute continuity of the field under such shifts); the difference of the two
normalised areas is strictly monotone in the size of the bump, so it is zero for at most one size, and Fubini gives a null set. In the case
of two disjoint sides use a bump in one of them; for a side and the complement of the other likewise. Simple loops with multiplicity one:
`S09.FullLoopComparison`, S02 (CLE4). -/
def Gap1 : Prop := ∀ᵐ w ∂sphereLoops, LoopsApart w

/-- Every disk of the tree inside a loop (not a root) has a loop of the sphere around it, one of whose sides has the area of the node, and all
such loops come near to the finite disks. Idea: at a positive address a the interface around the finite disk (`P1702.around`) has diameter
bounded below, as its perimeter is of order one and flags are small; by `S09.FullLoopComparison` in `SpatialComparison` it is matched with a
loop i of the sphere, constant along a subsequence. The placed area of its side tends to the area of the side of i, as the trace has area zero
(second half of `LoopsApart`; portmanteau, `P1702Sides`, `P1702Weak`); in the unit of area this is `nodeArea` (the ring has o(1)), with
total `exp (2 h)` by the last clause of `SpatialComparison`. This is `Bounds`. By the first half of `LoopsApart` no other occurrence satisfies `Bounds`,
so the limit is the same along all subsequences, and the points of its trace are near to the interface, which runs next to the finite
cell. Change to the chart `marks`: `gaugeMap` is a homeomorphism; state and loops are moved by it (`P1655`, `gaugeTarget`), the side bits may
change, therefore `Bounds` has "some side". Use `P1702`, `P1656`, `P1655.spatial_of_surface`, `P872.present_ae`. -/
def Gap2 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ᵐ ω ∂x.primary.law, LoopsApart (gaugeTarget .marks (x.sphere ω).1) → LoopsFit x ω

/-- A cut of the clock of a node: the start, a jump, or a neutral mark. -/
def IsCut (m : MosaicMarks) (v : S12.PrimaryNode) (θ : ℝ≥0) : Prop :=
  θ = 0 ∨ P1153.G (P1153.path v) θ ≠ 0 ∨
    ∃ (lo hi : ℚ) (k : ℕ), 0 ≤ lo ∧ lo < hi ∧ (θ : ℝ) = mosaicTime m (.mark lo hi k)

/-- Neutral marks, and rational fractions between two different cuts, are no jump times. Idea: a path has countably many jumps. If a mark
occurs, the time is an affine function of a uniform variable with a slope which is not zero (two marks of one number k: both slopes are
positive), independent of the path; Fubini. Without a mark: start and a jump, or two jumps, and a third jump at a fixed ratio between them. For
the stable process this is null, as the jump times above a level are a Poisson process independent of the sizes; the paths of the nodes
are transforms of it which are absolutely continuous before a time below the life time. The property of one path is null measurable as in
`P1160Good.good_null`; it goes to the limit trees by `P1159.raw_has` and `P1159.exact_has` as `P560.Kind.nice` (the scale is allowed: the
property does not change if time is multiplied by a constant). Start from `P1160Quiet`, `P1160.quiet_ae`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P560.Kind p →
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ a v, (p.limit z.1).tree a = .inr v →
      (∀ (lo hi : ℚ) (k : ℕ) (σ : ℝ≥0), 0 ≤ lo → lo < hi → (σ : ℝ) = mosaicTime z.2 (.mark lo hi k) → P1153.G (P1153.path v) σ = 0) ∧
      ∀ θ θ' : ℝ≥0, IsCut z.2 v θ → IsCut z.2 v θ' → θ ≠ θ' → ∀ r : ℚ, 0 < r → r < 1 → ∀ σ : ℝ≥0,
        (σ : ℝ) = θ + r * ((θ' : ℝ) - θ) → P1153.G (P1153.path v) σ = 0

/-- The shape of a part of a sweep, a terminal or a bridge, from the view (given that fractions of cuts are no jumps, Gap3). Idea: the
address of the request leads to a fixed primary caller (`P1376.follow`, `P1374.jump_kid`), the jump of a given cutoff and rank to a fixed jump of
the limit path (`P1374.jump_selected`), both read from the tree (`P1376.rk`, `free`). A part of a sweep between the fractions s and t is
`exploredCell` between first + ⌊s·len⌋ and first + ⌊t·len⌋, cut off at the ends; the times are θ + s(θ' - θ), again no jumps by Gap3, or the
two ends themselves with the step after a jump on the left and the step at a jump on the right: the other sides are forbidden by
`MosaicPiece.Separate` with the piece of the designated jump. Kind 0 if the interval is empty after cutting to [0,1]. Terminal: kind 2,
whatever s and t are. Bridge: kind 3 at the time of the jump. Fresh: kind 0. The function is a formula in tree and marks, so it serves both
surfaces; Borel: the jump times are countably many Borel functions (`P1823.jumpTime`), the selection is a countable case distinction. The
base facts hold almost surely by `P964.base_ae`, for exact sizes too (`P964Exact`), via `P1621.kind_of_surface`. -/
def Gap4 : Prop :=
  CriticalFK.P1823.Gap3 → ∀ c, Used c → ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
    (∀ r, pieceRequest c b k = some r → isRing r = false) → ReadBy Alike (shapeReading c b k s t)

/-- The shape of a part of a ring (face, chunk, central ring), from the view. Idea: the slice between the fractions s and t of the piece runs over
the outer bases between u + s(v-u) and u + t(v-u), in the unit of the outer length and cut off at 0 and 1 (u = 0, v = 1 for a face). For
a face step the birth b is the child which is cut off, a fixed primary address (`P1481` gives `FixedFace` from the selectors); its labels lie at the
places `labelAt` on the boundary, and the outer base over a label is at `P1480.turnTo left` of this place, where the side `left` is a bit of the
tree. So (α,β) is the interval or its mirror image. That a label strictly inside has its edge in the slice is `P1480.entry_track` with
`P1480.face_track`; that finitely many edges come near to every point of the slice is `P1480.covered` (`RingMesh`, `SliceBalance`, labels are dense).
Central ring: b = [], base number = slot number, `P1378.ring_touch`, `P1378.letter_at`. Those lemmas are for fan samples; for surfaces repeat them with
the limits of the labels from `PrimaryLabels` (part of `P560.Kind.basic`), no fan is needed. Labels: distinct places in (0,1), dense (for exact
sizes too: `P1159.exact_has`). Kind 0 if the interval is empty. Borel as in Gap4. -/
def Gap5 : Prop :=
  ∀ c, Used c → ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
    (∃ r, pieceRequest c b k = some r ∧ isRing r = true) → ReadBy Alike (shapeReading c b k s t)

/-- The limit of the steps between two times, or of the disk which is left at a time, is the closure of the loops born below the jumps in this set
of times. No chart, one surface. Idea. Lower bound: a child cut off at a jump strictly inside belongs to A j from some size on
(`P1374.jump_kid`, `At.near`), all disks below it lie in its cell, and every point of a loop around one of them is near to its finite disk
(`LoopsFit`). Upper bound for the points of A j: by `SweepMesh` (`P1374.big_near`, `P1374.follow`) a point lies in the cell of one of finitely many children cut
off at jumps in the open interval, up to ε: near an end the steps are small as `Stop` puts a jump at the end outside, and jumps are dense (`P1160.Good.dense`);
kind 2: late survivors are small (`EndMesh`). Inside a child go down: a cell is up to ε covered by the cells of finitely many children, and all but finitely
many cells are smaller than ε (`S12.L7_2_mesh_exact`, clause `near` of `P1376.Good`); below every node there is a positive one with small cell (`P1374Main`,
`Positive`), whose loop is near by `LoopsFit`. The chart `marks` is a homeomorphism of the sphere. -/
def Gap6 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ᵐ ω ∂x.primary.law, LoopsFit x ω → ∀ (A : Parts x.primary ω) (q : Shape), (q.1 = 1 ∨ q.1 = 2) → Follows x.primary ω A q →
      spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = shapeSet (treeView x ω) q

/-- The limit of the active edge before a jump is the germ at this time, and the limit of a slice of a ring is the closure of the germs at the
targets with labels in the interval. No chart, one surface. Idea. Kind 3: short windows before τ without large jump are small (`SweepMesh`), and the
active edge before the jump is near to them (`P1376.pin`), so germ and limit are one point; windows are not empty since jumps are dense and below every
child there is a positive node with a loop near to its finite disk (`LoopsFit`). Kind 4: let n be a label of the birth b. Its edge is the same edge in
every disk which inherits the list and keeps n; after at most n steps down n is the first label, so it is the target of a disk d (`P560.LabelFine.target`,
`P1479Pin.pinned`), and `IsRest` holds for this d only. The survivors of d shrink to the target edge (`EndMesh`), and the windows of d just before its life
time lie in them: the edge n converges to the one point of `germ v d (life d)`. With the two clauses of `FollowsArc` the limit of A j is the
closure of these points. -/
def Gap7 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ᵐ ω ∂x.primary.law, LoopsFit x ω → ∀ (A : Parts x.primary ω) (q : Shape), (q.1 = 3 ∨ q.1 = 4) → Follows x.primary ω A q →
      spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = shapeSet (treeView x ω) q

/-! The assembly. -/

theorem upperLimit_empty {A : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j = ∅) : spatialUpperLimit A = ∅ := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have h1 : (⋃ j ≥ k, A j) = ∅ := by simpa only [iUnion_eq_empty] using hk
  have := mem_iInter.1 hz k
  rw [h1, closure_empty] at this
  exact this

/-- A piece which the chart does not have. -/
theorem no_piece {c : FiniteChartCode} {b : Fin c.blocks} {k : ℕ} (h : pieceRequest c b k = none) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (s t : ℚ) : refinedCell c b x P m (.inr (k,s,t)) = ∅ := by
  have h1 : blockPiece c b x P m k = none := by
    unfold blockPiece
    unfold pieceRequest at h
    cases hi : (c.groups.getD b.val [])[k]? with
    | none => rfl
    | some i =>
      simp only [hi, Option.bind_some] at h
      simp [finiteMosaicPieces, h]
  simp [refinedCell, h1]

theorem shapes_of (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) {c : FiniteChartCode} (hc : Used c) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) :
    ReadBy Alike (shapeReading c b k s t) := by
  cases hr : pieceRequest c b k with
  | none =>
    intro κ κ' Ω Ω' _ _ x y T T' F F' L N _ _ _
    refine ⟨fun _ => (0, [], 0, 0), measurable_const, ?_, ?_⟩ <;>
      exact Eventually.of_forall fun z => by simp [shapeReading, Follows, no_piece hr]
  | some r =>
    cases hq : isRing r with
    | true => exact h5 c hc b k s t ⟨r, hr, hq⟩
    | false =>
      refine h4 h3 c hc b k s t fun r' h' => ?_
      rw [hr] at h'; cases h'; exact hq

theorem limits_ae (hC : S02.CLE4SphereLaw) (h1 : Gap1) (h2 : Gap2) (h6 : Gap6) (h7 : Gap7) {κ : SurfaceKind} {Ω : Type}
    [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ (A : Parts x.primary ω) (q : Shape), Follows x.primary ω A q →
      spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = shapeSet (treeView x ω) q := by
  have h8 : ∀ᵐ ω ∂x.primary.law, LoopsApart (gaugeTarget .marks (x.sphere ω).1) := by
    obtain ⟨hm, he, -⟩ := target_law hC hx
    have h9 : ∀ᵐ p ∂sphereLoops.prod (heightLaw κ), LoopsApart p.1 := Measure.quasiMeasurePreserving_fst.ae h1
    exact ae_of_ae_map hm.aemeasurable (he.ae_le h9)
  filter_upwards [h8, h2 κ Ω x hx, h6 κ Ω x hx, h7 κ Ω x hx] with ω g1 g2 g6 g7 A q hq
  by_cases k1 : q.1 = 1 ∨ q.1 = 2
  · exact g6 (g2 g1) A q k1 hq
  by_cases k2 : q.1 = 3 ∨ q.1 = 4
  · exact g7 (g2 g1) A q k2 hq
  rw [not_or] at k1 k2
  simp only [Follows, k1.1, k1.2, k2.1, k2.2, ite_false] at hq
  simp only [shapeSet, k1.1, k1.2, k2.1, k2.2, ite_false]
  exact upperLimit_empty (hq.mono fun j hj => by rw [hj, image_empty])

/-- **`P1621.Gap5` from the seven pieces.** `hC` gives the law of the marked sphere in the chart `marks` (`P701.target_law`). -/
theorem Gap5_plan (hC : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.P1823.Gap1) (h2 : CriticalFK.P1823.Gap2)
    (h3 : CriticalFK.P1823.Gap3) (h4 : CriticalFK.P1823.Gap4) (h5 : CriticalFK.P1823.Gap5) (h6 : CriticalFK.P1823.Gap6)
    (h7 : CriticalFK.P1823.Gap7) : CriticalFK.P1621.Gap5 := by
  intro c hc b k s t κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy hR
  have := P599.Cut.markLaw_sfinite
  obtain ⟨g, hg, g1, g2⟩ := shapes_of h3 h4 h5 hc b k s t κ κ' Ω Ω' x y T T' F F' L N hx hy hR
  refine ⟨fun v => placesOf (shapeSet v.1 (g v)), places_measurable.comp (measurable_fst.prodMk hg), ?_, ?_⟩
  · filter_upwards [g1, (charts_ac x c).ae_le (Measure.quasiMeasurePreserving_fst.ae (limits_ae hC h1 h2 h6 h7 hx.1))] with z e1 e2
    exact congrArg placesOf (e2 _ _ e1)
  · filter_upwards [g2, (charts_ac y c).ae_le (Measure.quasiMeasurePreserving_fst.ae (limits_ae hC h1 h2 h6 h7 hy.1))] with z e1 e2
    exact congrArg placesOf (e2 _ _ e1)

end CriticalFK.P1823
#print axioms CriticalFK.P1823.Gap5_plan
