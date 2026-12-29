import CriticalFK.P1996Locate
import CriticalFK.P1622Assembly
import CriticalFK.P703Surface

/-! P1996: PLAN for the corrected text of `P1998.Gap9`: `Goal` = `Places P1856.part`.
Proved, in P1996Move, P1996Match, P1996Pieces, P1996Parts, P1996Locate: the change of frame and unit; the finite pieces of a chart belong to spots (address and times); the partner of a sweep of x is found by
`Passages`, the one of a remaining cell by `Ends`; by uniqueness it is the piece of y, so times, fractions, children and ranks correspond; every part lies in W.
* Gap1, Gap2, Gap3: one surface, no pair: limits of parts, entries, uniqueness.
* Gap4, Gap5: two surfaces, rings: proper arcs, whole rings. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

/-- The corrected goal: `P1998.MovedPlaces` for parts which never leave their piece (`min t 1`) and with whole rings refined (`P1856.part`). -/
def Goal : Prop := Places P1856.part

/-- **Limits of windows and remaining cells.** For almost every sample the limit of the finite cells which a caller cuts off between two stops is the closure of the limit cells `core` of the children born strictly between, and the limit of the remaining
disk is the closure of the children born later. No chart, one surface. Idea: it is `P1823.Gap6` (proof `P1847.Gap6_of`; copy its scheme) with `core` of the children in place of the loops of the sphere, so without `LoopsFit`.
Lower bound: a child born strictly inside is cut off between the steps f j and h j from some size on (`P1374.jump_kid`, `P1374.At.near`), and every point of its `core` is near to its finite cell (`P1587.core_fill`).
Upper bound: by the mesh of sweeps (`P1374.big_near`, `P1374.follow`, `P1847`) a point of A j lies up to ε in the cell of one of finitely many children with a jump in the open interval, as `P1823.Stop` puts a jump at an end outside;
kind rest: late survivors are small (`EndMesh`). The limit of the finite cells of one child lies in its `core`: the cell is covered up to ε by late existing descendants (`P1587Descend`: `limitCells`, `fine_ae`, `Fine.limit_subset`, there
for `.free`; repeat it for exact sizes, `P964Exact`). Jumps are the births of children: `BornAt` against `P1153.G`: `P1160Good`, `P1374.At`. Chart `marks`: `gaugeMap` is a homeomorphism, `gaugePlacement` is the placement followed by it
(P1847 does this step). -/
def Gap1 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ᵐ ω ∂x.primary.law, ∀ (A : P1823.Parts x.primary ω) (a : S12.Address) (s t : ℝ≥0),
    (P1823.FollowsWindow x.primary ω A a s t → spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = span (surfaceInput x ω) a s t) ∧
    (P1823.FollowsRest x.primary ω A a s → spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = rest .marks (surfaceInput x ω) a s)

/-- **Entries of a block, one surface.** Given the spots of the pieces (`Located`, proved in `P1996Locate`): entry number i below the number of terminals is the remaining disk of its terminal, and below it the children cut off later,
numbered by decreasing perimeter; the other entries are the children of all sweeps of the block together, by decreasing perimeter; below an entry the places are the limit cells of the primary callers. Idea. The numbers of the layout:
`P1118.terminal_group`, `P1994.sweep_group`; every sweep of the group has rows `.left`, `.right` (`I01.pieceRows`, `P552.realized_rows`), so it is in the layout. Finite entries: `I01.blockDisks` sorts with `mergeSort` by perimeter,
`I01.blockEntry` gives `sweepEntry` = `detachedCaller` (a child of the primary caller, by the clause `caller` of `Located`) or `terminalEntry` (pool, labels and active edge are kept, so its children are the later children of the caller).
Limit: finitely many perimeters are above a level and those of different children differ almost surely (jumps of stable processes; the perimeter of the survivor of a route goes to 0), so the child of rank n is fixed from some size on, as in
`P1340Entry`, `P1469` (`Unique`), `P1374.jump_kid`; ranks exist, as a window has infinitely many jumps. Below it `P1587.descend_cell`, `P1587.cell_below`; the limit of a primary cell is its `core` (as in Gap1: `P1587.core_fill`,
`Fine.limit_subset`); root of a terminal: `P1994.reroot_cell` and the limit of the remaining disk, as in Gap1. -/
def Gap2 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ c : FiniteChartCode, ∀ᵐ z ∂allChartMeasure x.primary c, ∀ b l, Located x c b z l → EntriesAt x c b z l

/-- **Different spots show different sets, one surface.** Almost surely: if the closures of the children which a cuts off in (s,t) and which a' cuts off in (s',t') are the same set, then a = a', s = s', t = t'; the same for the children after s.
Idea: every limit cell of a caller has inner points, and inner points of the cell of a child of a are not in the closure of the other children (and not in cells of callers which are not comparable): `P1587Barrier`
(`Barrier.disjoint`), `P1587Limit`, S07 (`S07.P5_3`: distinct cells touch at boundaries only), `K13P598`. Case a = a', s < s': jumps are dense (`P1160.Good.dense`, `Good.jumps`), so a child born in (s,s') belongs to the first set only.
Case a' below a, a' not a: the second set lies in the cell of one child of a, the first has infinitely many children. Not comparable: disjoint inner points. The roots [] and [0] are the two sides of the central loop. All present
nodes are `Good` (`P1692.base_ae`), so positive life time is enough. Chart `marks`: homeomorphism. -/
def Gap3 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ᵐ ω ∂x.primary.law, Unique (surfaceInput x ω)

/-- Rings of twins: the parts are the same sets. -/
def RingParts (Q : ∀ c : FiniteChartCode, Fin c.blocks → ℕ → Prop) : Prop := MovedHave fun x y _ _ z a _ e e' q =>
  ∀ k, (∃ r, P1823.pieceRequest e.1 e.2 k = some r ∧ P1823.isRing r = true) → Q e.1 e.2 k → ∀ u w : ℚ,
    limitOf P1856.part y e'.1 e'.2 q.2 (.inr (k,u,w)) = affineSphere z a ⁻¹' limitOf P1856.part x e.1 e.2 q.1 (.inr (k,u,w))

/-- **Proper arcs of rings.** The piece k of x is a chunk of a ring which is not the whole ring; it lies in W, and the whole piece of y is the same set (`MovedCharts`). Then the parts between equal fractions are the same sets. Idea. The limit of a slice is
an arc of the loop around the caller (`P1867.one_piece`, `P1867.partShape`; `P1823.shapeSet` with `P1848.Gap7_of`, `P1823.limits_ae`), so both loops have this arc in common; loops of the sphere do not touch, so they are the same loop in W
and `Rings` gives the same signs, that is the same direction. So start and end of the two arcs are the same points. The boundary length along the arc is a local function of the field near it (`S04.L4_5`, `S09.IntrinsicLengthCorrect`,
P1992Rings uses it for the same purpose), and the fields differ on U by the similarity and the constant - log t (`MovedLink.fields`), so the lengths of all arcs in W have one factor and equal fractions of the length give the same arc.
Labels are dense on the ring with places proportional to the length (`P1867.full_ae`). If the fractions leave nothing of [0,1] both parts are empty. The request of y has the same kind (`kind_same`) and is no whole ring,
as its set is no closed loop. -/
def Gap4 : Prop := RingParts fun c b k => ¬ WholeRing c b k

/-- **Whole rings.** The piece k of x is a whole ring (a face step, a chunk or central ring from start to end) in W; the part between two fractions is the slice of the ring from its base 0. Idea. As in Gap4 the two loops are the same set in W, with the same
direction and proportional lengths (the whole loop lies in W). It remains that both rings begin at the same point. Ring of a positive child: the base 0 is where the parent found it, the point of the route of the parent at the birth τ; a short
passage of the parent around τ lies in W, as its trunk shrinks to this point (`P1823.germ`, `P1848`), and `Passages` gives a passage of a caller of y with a child born at the corresponding time (`KidMatch`: same cell in W), which is the caller of
the ring of y, as a loop has one positive caller; equal trunks for all short passages give the same point. `P1996.passage_partner` is close to this step. Central ring: `P1622.SameStart` (in `RoutesAgree`): the central loop lies in W, so sources and
labels of [] and [0] are equal; base numbers are slot numbers (`P1378.ring_touch`, `P1378.letter_at`). Then an interval of fractions holds the same labels in both, and a slice is the closure of their edges (`P1823.FollowsArc`,
`P1848.Gap7_of`). -/
def Gap5 : Prop := RingParts WholeRing

/-! ### Assembly -/

/-- Statements about all charts of one surface, under the law of points. -/
theorem charts_pt (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hx : IsSurfaceBlocks κ x T F L) {A : FiniteChartCode → Ω × MosaicMarks → Prop} (h : ∀ c, ∀ᵐ z ∂allChartMeasure x.primary c, A c z) :
    ∀ᵐ p ∂ptLaw x, ∀ c, Charted x c (ptChart p) → A c (ptChart p) := by
  refine ae_of_ae_map ptChart_measurable.aemeasurable (p := fun z => ∀ c, Charted x c z → A c z) ?_
  rw [ptLaw_chart hi hx.1]
  refine ae_all_iff.2 fun c => ?_
  have hn : NullMeasurableSet (⋃ bound, stableChartEvent x.primary c bound) (x.primary.law.prod mosaicMarkLaw) :=
    NullMeasurableSet.iUnion fun bound => (hx.2.2.2.2.2.1.2.2 c bound).1
  exact (ae_restrict_iff'₀ hn).1 (h c)

theorem sample_pt (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) {A : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, A ω) : ∀ᵐ p ∂ptLaw x, A (ptChart p).1 := by
  have := P599.Cut.markLaw_sfinite
  refine ae_of_ae_map ptChart_measurable.aemeasurable (p := fun z => A z.1) ?_
  rw [ptLaw_chart hi hx]
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- What is known of one surface at almost every point. -/
theorem known_pt (hi : FieldInputMeasurable) (h1 : Locates) (h2 : Gap1) (h3 : Gap2) (h4 : Gap3) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) : ∀ᵐ p ∂ptLaw x, Unique (surfaceInput x (ptChart p).1) ∧ Function.Injective (surfaceInput x (ptChart p).1).2.1.1.1.2 ∧
      ∀ c, Charted x c (ptChart p) → ∀ b, Grouped c b ∧ ∃ l, Read x c b (ptChart p) l := by
  filter_upwards [sample_pt hi hx.1 (h4 κ Ω x hx.1), sample_pt hi hx.1 (P703.surface_marks hx.1), sample_pt hi hx.1 (h2 κ Ω x hx.1), charts_pt hi hx (h1 κ Ω x hx.1), charts_pt hi hx (h3 κ Ω x hx.1)]
    with p a1 a2 a3 a4 a5
  refine ⟨a1, a2, fun c hc b => ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    obtain ⟨j, hj⟩ := Eventually.exists hn
    exact grouped_of hj.2 b
  · obtain ⟨l, hl⟩ := a4 c hc b
    exact ⟨l, read_of a3 hl (a5 c hc b l hl)⟩

/-- **The corrected text of `P1998.Gap9` from the five gaps.** -/
theorem Goal_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h2 : CriticalFK.P1996.Gap1) (h3 : CriticalFK.P1996.Gap2)
    (h4 : CriticalFK.P1996.Gap3) (h5 : CriticalFK.P1996.Gap4) (h6 : CriticalFK.P1996.Gap5) : CriticalFK.P1996.Goal := by
  have h1 := Locates_of hT hF
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ρ ha hρ U W hZ hW K hK hKW m Λ hΛ hl
  filter_upwards [hl, hΛ.fst_ae (known_pt hi h1 h2 h3 h4 hx), hΛ.snd_ae (known_pt hi h1 h2 h3 h4 hy),
    h5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ρ ha hρ U W hZ hW K hK hKW m Λ hΛ hl,
    h6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ρ ha hρ U W hZ hW K hK hKW m Λ hΛ hl] with q a1 a2 a3 a5 a6 e e' hc r
  obtain ⟨b1, l, b2⟩ := a2.2.2 e.1 (mem_iUnion.2 hc.1.1.2.1) e.2
  obtain ⟨b3, l', b4⟩ := a3.2.2 e'.1 (mem_iUnion.2 hc.2.1.1.2.1) e'.2
  refine ⟨parts_match (q := (ptChart q.1,ptChart q.2)) ht ha a2.2.1 a1.routes.2.1 a1.ends a3.1 hc b1 b3 b2 b4 (fun k hk u w => ?_) (refineCode r), Subset.trans ?_ (image_mono subset_closure)⟩
  · by_cases hq : WholeRing e.1 e.2 k
    · exact a6 e e' hc k hk hq u w
    · exact a5 e e' hc k hk hq u w
  · have hin := inside_of hc.2.1.2.2
    show limitOf P1856.part y e'.1 e'.2 (ptChart q.2) (refineCode r) ⊆ _
    rcases refineCode r with ⟨i, d⟩ | ⟨k, u, w⟩
    · exact hin.2 i d
    · exact (limit_sub k u w).trans (hin.1 k)

end CriticalFK.P1996
#print axioms CriticalFK.P1996.Goal_plan
