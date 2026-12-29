import CriticalFK.P2040Class

/-! P2040: PLAN for `P1552.Gap5` (two mates which meet jump alike). The words are in `P2040Defs`. Proved here (P2040Topo, Arc, Pair, Mates, Meet, Class): from the eight facts below the copies fall into
finitely many classes, and two copies of one class jump alike (`P2040.classes`). Way of proof: a route up to a meeting point in P is cut at a REFERENCE time (`Ref`: last marker, or the start). From there on it
stays in O₁ ⊂⊂ O and touches loops which are the same in both copies (`SameLoops`); up to there it has one of finitely many pasts and pictures (`Listed`); how the outside hangs together is one of
finitely many states (`ways_finite`, for tame sets). A positive jump is a loop which is touched first now, a negative one a component of what is left (`free`) which the route leaves for ever.
Gaps 1 to 4 and 8 are about ONE exploration, 5 to 7 about copies. None uses another one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552
open P598 (Inside)

/-- LOOPS. The pieces of the positive jumps of a visited caller are open Jordan disks in its region with disjoint closures; no trunk enters one; a route has a loop as piece exactly at the time > 0 at which it
touches it first; only finitely many leave a larger window (`few`, compactness). One fresh disk first (`P1862.OnFresh`), then all callers by `P1862.transfer` with `P1902.Gap3_of` and `P1992.lower`, as in
`P1991.good1_ae` and `P2042.firm_ae` (`P2042.few` and `P2042.Reg` give `few`; `P2005.finish_every`, `pinch`, gives `touch`; `P2057.piece_none` gives `none`). In the disk: loops found by two targets are found
before the separation or lie in disjoint pieces (`P2037.Fan`, `Split`, `Cut`), so they are equal or apart (`S44.IsTour.off`, `tours`, `P212.Ctx`, `Tour.loop_birth`, `off_born`); a loop has a positive
distance to the rim, so time 0 touches none; `first`: the trunk traces a loop when it meets it. `reg`: `P1864.mem_region`, `P231.fits_slot` (region = domain, seen in the sphere). -/
def Gap1 : Prop := Typical LoopFacts

/-- CUTS. `free n j u` = region minus trunk up to u minus the closed loops touched up to u. It is open: loops touched up to u are small up to finitely many and pile up only at the trunk (`P2042.Firm.small`). A
piece of a negative jump is a component of it with the tip on its rim, and later the route is in the closure of the part which is kept (`P2037.trunk_after`, `Cut.region`, `P149.bornRegion_off_target`);
two such closures have in common only the trunk up to u, the tip, and ends of arcs, and the trunk is simple (`P2038.level_every`). `conv`: if a component with the tip on its rim is left by the route, the target is
in another one, so it is cut off now (`P2037.piece_of`, `S07.jumpComponent`). `mark`, `side`: the rim of a piece on the side σ consists of rim, trunk and loops on this side (targets are on the rim; `P209.TwoSides`,
`K13.side_rule`), and just before the time u there are small loops on this side whose closed arcs lie on the rim of the piece (jumps are dense: `P472.jumps_dense`). Transfer to all callers as in Gap 1. -/
def Gap2 : Prop := Typical CutFacts

/-- TAME. For open N and compact K in N only finitely many components of (free minus finitely many closed loops) ∩ N meet K and lead out of N. Such components have diameter at least d(K,Nᶜ) > 0. (a) Only
finitely many components of `free n j u` are that large (pieces are small: `P2042.Firm.small`; loops as well). (b) One component Q is the image of the disk under a map φ which is continuous on the closed disk
(`P205Carath`, `P147.child_chart`, `P1862.CellsKept`, S05 `targetComponent`; `Realizes.charts` for the region). Take points a_i in φ⁻¹ of different components of Q ∩ N with φ(a_i) in K; a limit a has φ(a) in K, so
φ maps (small ball around a) ∩ disk into N; this set is convex, so connected, and holds infinitely many a_i: contradiction. (c) Closed loops of a finite list lie apart from each other and from the rim; near a point
of such a loop the outside is a half disk (Jordan curve: use the chart of the outside, `S05`), so the same compactness argument works. No probability besides (a), (b). -/
def Gap3 : Prop := Typical TameFacts

/-- SOURCES. The trunk of every route of n begins at the source of n, a point of its rim (`K13.source`, `S11.sourcePoint`; start of `S07` trunks, `P1860.nice_ae`). Given the charts, the sources of all numbers n are
independent (`K13.IsExploration.fresh`, `K13.freshLaw`, `S11.callerEndpointLaw`, `S11.seedLaw`) and the law of each has no atoms (length on the rim: `P228.CircleGood`, `P1863.GoodDisk.rim`, `P1853.charts_good`);
charts are injective on the closed disk (`P1863.embed_inj`). So for each pair n ≠ m the two points are different almost surely (Fubini in `freshLaw`); there are countably many pairs. The root point `D.2` is not
used: it is the touching point, not the source. -/
def Gap4 : Prop := Typical SourceFacts

/-- MARKERS. For P in O₁ in O there is ONE finite set M in O₁ off P for all copies, such that every route which runs from outside of O₁ into P passes a point of M between. One copy: only finitely many callers
reach P and leave O₁ (`P2006.Few`, `Frames`), and the routes of one caller agree up to their separation (`P2058.Once`, `P2037.Split`), with only finitely many large pieces, so there are finitely many arcs which cross
the ring O₁ minus closure P; every one contains a point of a finite set. All copies: finitely many classes, in one class every route has a partner with the same points of O in the same order
(`P2006.Crossing`, `SameWay`; for callers inside `P2006.Inner`; all proved, see `P2006Final`), so the marks of one representative serve the class; M is the union. `P2077.exists_markers` and `P227Big` make such marks for
arrivals; `P1552.Level.line` turns `FanBefore` into `Before`; arcs by continuity (`P2040.leave`). Tested: P empty, no copy which reaches P, a source in O₁. -/
def Gap5 : Prop := ∀ P O₁ O : Window, Inside P O₁ → Inside O₁ O → IsPreconnected (O₁ : Set ℂ) → IsPreconnected (O : Set ℂ) →
  P2006.OnPools fun U ω => Inside O U → ∃ M : Set Sph, M.Finite ∧ M ⊆ onSphere O₁ ∧ Disjoint M (onSphere P) ∧ ∀ s V, Tour (ω s) V → Marked M P O₁ (ω s) V

/-- LOOPS OF TWO COPIES. Finitely many classes; in one class, if routes of callers which look the same in O meet at a point of O₁, a loop which the one touches there has a partner which the other touches there, with
the same trace in X, found on the same side. A caller inside O is the same caller in both, with the same loops and routes (`P2006.Inner`, `Look`, `P1896.Twin`, `P1855.inside_same`). For a caller which leaves O: a loop
which stays in a window O' between O₁ and O is a loop of the signed field in O', which is the same in all copies (`K13.Knows`, `P2006.Matched`, `restrictCaller`: layers and grouping), and its side is read from the
order of the routes near it (`K13.side_rule`, `P209.TwoSides`) or from its coin, in S11's `restrictCaller`. Loops which meet O₁ and leave O' are finitely many in each copy, for finitely many
callers (`P2006.Few`, `P2042.few`); their traces in X are from a finite list (S11 P6_11 in the proved form `P2006.Frames` for the window X; layer cells: `P2072.Room`, `region_mem`): one more division into classes. Different
callers of one copy with routes near one point of O₁ do not look the same in O (argument of `P2058.Single`). -/
def Gap6 : Prop := ∀ O₁ O X : Window, Inside O₁ O → Inside O X → IsPreconnected (O₁ : Set ℂ) → IsPreconnected (O : Set ℂ) →
  P2006.OnPools fun U ω => Inside X U → Classes (fun w w' => ∀ V V', Tour w V → Tour w' V' → SameLoops O₁ O X w V w' V') ω

/-- FINITE LIST. For a finite set M of markers all copies together show at reference times only finitely many pasts in O (`key`) with pictures in X (`info`: region, trunk with touched loops, large loops). One copy:
finitely many callers run from outside of O₁ to P, or have their source in O₁ and leave O (`P2006.Few`, `P2042.few`); two routes of one caller which pass one marker agree up to it (prove it here from
`P2037.Split`, `Cut`, or take the finished theorem for `P2058.Gap1` if there is one), so finitely many states. All copies: take connected windows X' ⊃ X in every component of U which meets X (`P2006.exists_room`, `H24.split`); in one
class of `P2006.Crossing`, `Inner` for these windows every route has a partner with the same points and order in X', so with the same past in O and the same trunk in X; the touched loops have the same traces after one
more division (the finite list of traces: as in Gap 6), and regions have the same trace by `restrictCaller`. Sources of callers which leave O are points of the routes, so `Crossing` covers them. -/
def Gap7 : Prop := ∀ P O₁ O₂ O X : Window, Inside P O₁ → Inside O₁ O₂ → Inside O₂ O → Inside O X → IsPreconnected (O₁ : Set ℂ) → IsPreconnected (O : Set ℂ) →
  P2006.OnPools fun U ω => Inside X U → Listed P O₁ O₂ O X ω

/-- ONCE AND SINGLE for surfaces of random size. The two facts are `P2058.Gap1` and `P2058.Gap2`, but `P1993.EveryKind` asks a standard Borel sample space Ω and `P1552.Typical` does not. Nothing in
the proofs needs this (`P2037.coverings_every`, `P2038.level_every`, `P2005.finish_every` are for every Ω): take the main theorems of P2160 and P2161 in the form `IsSurface κ x → IsExploration q (inputLaw x) → ∀ᵐ …`
without the instance, and put κ = free. -/
def Gap8 : Prop := Typical fun w V => P2058.Once w V ∧ P2058.Single w V

/-- Almost every exploration has only one tour. -/
theorem tour_one (hF : CriticalFK.I01.FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel K13.Input Data} (hq : IsExploration q (I01.inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V V', Tour w V → Tour w V' → V = V' := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 := hq.shown
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  exact (ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => K13.Realizes r.1 r.2) (by fun_prop) h).mono fun w hw V V' h1 h2 =>
    K13.tour_unique (fun n hn => (hw.charts n hn).2.1) h1.1 h2.1

/-- The windows between P and O, and one which holds O and W. -/
theorem exists_windows {W P O U : Window} (hW : Inside W U) (hP : Inside P O) (hO : Inside O U) (hOc : IsPreconnected (O : Set ℂ)) :
    ∃ O₁ O₂ O₃ X : Window, Wins P O₁ O₂ O₃ O X W ∧ IsPreconnected (O₁ : Set ℂ) ∧ closure (onSphere W) ⊆ onSphere X ∧ Inside X U := by
  obtain ⟨O₃, a1, a2, a3⟩ := H24.hold hOc hP.1 hP.2
  obtain ⟨O₂, b1, b2, b3⟩ := H24.hold a1 hP.1 a2
  obtain ⟨O₁, c1, c2, c3⟩ := H24.hold b1 hP.1 b2
  obtain ⟨L, l1, l2, l3⟩ := exists_compact_between (hO.1.union hW.1) (U.isOpen : IsOpen (points U)) (union_subset hO.2 hW.2)
  let X : Window := ⟨interior L, isOpen_interior⟩
  have hX : Inside X U := ⟨l1.of_isClosed_subset isClosed_closure (closure_minimal interior_subset l1.isClosed), (closure_minimal interior_subset l1.isClosed).trans l3⟩
  have hWX : Inside W X := ⟨hW.1, subset_union_right.trans l2⟩
  exact ⟨O₁, O₂, O₃, X, ⟨⟨hP.1, c2⟩, c3, b3, a3, ⟨hO.1, subset_union_left.trans l2⟩, on_mono hWX⟩, c1, closure_on hWX, hX⟩

/-- **The plan for `P1552.Gap5`.** -/
theorem Gap5_plan (hF : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P2040.Gap1) (g2 : CriticalFK.P2040.Gap2) (g3 : CriticalFK.P2040.Gap3) (g4 : CriticalFK.P2040.Gap4)
    (g5 : CriticalFK.P2040.Gap5) (g6 : CriticalFK.P2040.Gap6) (g7 : CriticalFK.P2040.Gap7) (g8 : CriticalFK.P2040.Gap8) : CriticalFK.P1552.Gap5 := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hO
  obtain ⟨p1,p2,p3,-⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨O₁, O₂, O₃, X, c, c1, hWX, hXU⟩ := exists_windows hW hPO hOU hO
  have h1O : Inside O₁ O := ⟨c.h2.1, c.h2.2.trans (subset_closure.trans (c.h3.2.trans (subset_closure.trans c.h4.2)))⟩
  have h2O : Inside O₂ O := ⟨c.h3.1, c.h3.2.trans (subset_closure.trans c.h4.2)⟩
  have hs : ∀ᵐ w ∂K13.jointInput x q, (∀ V V', Tour w V → Tour w V' → V = V') ∧ ∀ V, Tour w V → LoopFacts w V ∧ CutFacts w V ∧ TameFacts w V ∧ SourceFacts w V ∧ P2058.Once w V ∧ P2058.Single w V := by
    filter_upwards [tour_one hF hb.1 hq, g1 Ω _ x T F L hb q hq, g2 Ω _ x T F L hb q hq, g3 Ω _ x T F L hb q hq, g4 Ω _ x T F L hb q hq, g8 Ω _ x T F L hb q hq] with w a0 a1 a2 a3 a4 a5
    exact ⟨a0, fun V hV => ⟨a1 V hV, a2 V hV, a3 V hV, a4 V hV, a5 V hV⟩⟩
  have k1 := onCopies_typical (κ := κ) (U := U) hs
  have k5 := g5 P O₁ O c.h1 h1O c1 hO Ω _ x T F L hb q hq U hU κ hκ hK
  have k6 := g6 O₁ O X h1O c.h5 c1 hO Ω _ x T F L hb q hq U hU κ hκ hK
  have k7 := g7 P O₁ O₂ O X c.h1 c.h2 h2O c.h5 c1 hO Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  filter_upwards [k1, k5, k6, k7] with l l1 l5 l6 l7
  filter_upwards [l1, l5, l6, l7] with ω b1 b5 b6 b7
  obtain ⟨M, m1, m2, m3, m4⟩ := b5 hOU
  exact (classes c hWX m1 m2 m3 m4 (b7 hXU) (fun s => (b1 s).1) (fun s V hV hG => by
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (b1 s).2 V hV
    exact ⟨hG, r1, r2, r3, r4, r5, r6⟩) (fun s V hV => by
    obtain ⟨r1, r2, r3, -⟩ := (b1 s).2 V hV
    exact ⟨r1, r2, r3⟩) (b6 hXU)).mono fun s t h _ V V' hV hV' hG hG' _ => h V V' hV hV' hG hG'

end CriticalFK.P2040
#print axioms CriticalFK.P2040.Gap5_plan
