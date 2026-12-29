import CriticalFK.P2024Twins
import CriticalFK.P1998Plan

/-! PLAN for `P1998.Gap2`. The deterministic part is proved (P2024Thread, P2024Window, P2024Place, P2024Twins): from what ONE surface shows, orders and sides of twins agree. Left: what one branch shows (1, 2), its transport
to all callers of a surface (3), and what one block shows (4 to 7). None uses another one; no gap speaks of two surfaces. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2024
open I01 P701 P1622 P1624 P598 P1998

/-- Contacts of one branch (`Contacts`, P2024Defs). `before`, `after`: for times below the lifetime this is `P228.root_and_avoid` with `P228.closure_child`; at the lifetime the trunk is at the target, which has height 0 on
both sides, while points of a disk have height > 0. `apart`: the closure is the open disk with the image of the window [contourBefore, contourAfter] of its jump; the open disks are disjoint, and two windows on different
sides meet only through links between the two sides, which are the trunk (`P2012Pos.meet`, `polar`, `ht_cont`); a common point is thus a trunk point, and by `before`/`after` for both disks one of the two tips. `late`: a
trunk point on the later disk d' at the time t < d.time links the tip at t with the window of d' (`P228.contact_tip`); the link goes across contourAfter of d, whose height is the value of the side after d; the hypothesis says
that the side was above this value on (s, d.time), so the link would need a lower minimum; the case of equality is excluded by `Polarity.1` (`RecordLink`). Files: P2024Defs, P228Avoid, P228Main, P2012Pos, P149Contacts,
P149TrunkSeparation, P1860Cut (`ae_run`: how to pass to `cutMix`). Named steps: S07.P5_3, S07.L5_5a (proved: `P149.L5_5a_of`). -/
def Gap1 : Prop := ∀ σ : Measure (ℝ × ℝ), S07.SplitLaw σ → ∀ᵐ p ∂S07.cutMix σ, Contacts (S07.cutReadout 2 p)

/-- Neighbours in one branch (`Neighbour`): shortly before a negative disk d (time τ, value ℓ before the jump on its side) there is a positive disk on the same side which has with d a common point off the trunk. The side
comes to τ with dips: m(u) = inf over [u,τ) is < ℓ and tends to ℓ, as the copy before the jump has no backward link (S07.L5_5a). For h in (m(u₀), ℓ) let q(h) be the last position before the window of d with height h; it is
linked with the point of the window of d of height h. If q(h) lies strictly inside the window of a jump g in (s, τ), then g is an up jump, so a positive disk, and the point is on both rims and off the trunk (`Polarity`).
Otherwise q(h) is a tip t(h) for ALL these h; then trunk ∘ t is continuous (it runs along the rim of d), the trunk is a homeomorphism onto its image, so t is continuous and not constant and covers an interval of times
without a jump of this side: against the density of the jumps on each side. No statement on points which are never hit is needed. Files: P2024Defs, P228Avoid, P2012Pos, P149TrunkEmbedding, P149Skeleton, P149Density,
P1860Cut. Named steps: S07.P5_3, S07.L5_5a (proved: `P149.L5_5a_of`). -/
def Gap2 : Prop := ∀ σ : Measure (ℝ × ℝ), S07.SplitLaw σ → ∀ᵐ p ∂S07.cutMix σ, Neighbour (S07.cutReadout 2 p)

/-- From one branch to every caller of a surface (`Walked`); the two facts on a branch are hypotheses here and are only carried over. The run of the caller a is the end, from the start of the visit on, of one branch
of the exploration; almost every branch is a scaled run under `cutMix unitSplit` (`P1860.split_mix`, `P1860.branches_run`, `P230.Shifted`, `P230.RunScaled`), so `Contacts` and `Neighbour` hold for the branches of all
visits (first lemma: both are invariant under the scaling of time and lengths). Curve: c t = embed (completedTrunk (start + t)); it is continuous and injective (`CompletedSimpleTrunk`), and `curve` is `P2036.Ready.trunk` for
t below the lifetime; for t = Z the small children have small diameter. Births, signs and sides of the children: `P2036.Ready` (`born`, `sign`, `touch`, `time`), `P1552.core_of` and `P1863.embed_inj` for the cells as images of
the closed disks. `turn`: a positive child on the right side is the one with the up bit (`toBool`). `few`: finitely many jumps of size at least ε. Files: P2024Defs, P2036 (all), P2082 (`good_ae`), P1860Law, P1860Cut,
P1860Nice, P1863Cut, P1552Core. Named steps: as in `P2082.good_ae`. -/
def Gap3 : Prop := (∀ σ : Measure (ℝ × ℝ), S07.SplitLaw σ → ∀ᵐ p ∂S07.cutMix σ, Contacts (S07.cutReadout 2 p)) → (∀ σ : Measure (ℝ × ℝ), S07.SplitLaw σ → ∀ᵐ p ∂S07.cutMix σ, Neighbour (S07.cutReadout 2 p)) →
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ᵐ ω ∂x.primary.law, Walked (surfaceInput x ω)

/-- Nodes of entries (`NodePlace`): the node a of entry i of a block is a caller l of the surface, from a time s₀ on (s₀ > 0 only for the root of a terminal) up to its end; its children are the children of l after s₀, ranked by size;
place, sign, direction, time and side agree. The caller of an entry: `P2079.entry_limit`, `route_rank`, `sweep_rank` with `P1996Locate.Locates_of`; the children below: `P1771.kids_after`, `node_route`, `node_first` and
`P1771.split`; ranks: `P1772Ranks.Stands`, `owned_iff`. A route fixes τ and σ on its children (`jump` and `distinct`), so it is enough to give one route with the wanted properties. The hypothesis `IsRoute` makes the node
present (an absent node has a constant path). Files: P2024Defs, P2079 (all), P2080, P1771 (all), P1772Ranks, P1996Locate, P1996Parts (limits of refined cells), P1694. Named steps: those of `P2079.Gap2_of` (S48.TreeExists,
S48.FanTheorem, S02.T1_1, S08.P5_9), S08.P5_11, I01.ChartsFromInput. -/
def Gap4 : Prop := OnSurfaces NodePlace

/-- Labels tell the order (`LabelOrder`): at a present node with a route, the label with the least number is the target; two children keep labels of the left side of the rim, and for any two such children the one whose label is nearer to
the source is cut off first, both are negative, on side 0, and the first one is a record of side 0. A child with source fraction 0 which keeps labels of its caller is cut off from the rim, so it is negative
and starts at the point where the trunk closes it; the labels on it are an arc of the rim (`P1691Labels.child_arc`, `arc_child`), and the arcs follow each other in time, as a record of the side at
height h uncovers the rim at the distance h from the source. Existence: labels are dense on the rim, and side 0 has infinitely many records, so two children with labels are there. Numbers of labels are the same in the
lists of a node and of a child which goes on with it. Files: P2024Defs, P1294Defs (`FirstLabel`), P1771Names (`EntryOK`), P1771 (`Site`, `entry_ok`, `site_ok`, `place_lt`), P1691Labels, P1772Ranks. Named steps: S08.P5_9,
S08.P5_11, I01.ChartsFromInput. -/
def Gap5 : Prop := OnSurfaces LabelOrder

/-- Sweeps (`SweepPlace`): sweep number k of the block is a caller l of the surface in a window [s₀, s₀+ζ]; its entries are exactly the children born inside, with the same times, sides, signs and places; and entry i lies in the part up
to the fraction u of the piece exactly if it is cut off before s₀ + uζ. The window and the route: `P2079.table_exists`, `P1772.sweep_window`, `sweep_route`; the entries: `P2079.windows_apart`, `sweep_rank`, `entry_limit`. The
parts: `P1996.Located.sweep` (the piece `.inr (p,0,u)` follows the window from s₀ to `cutTime s₀ (s₀+ζ) u`) with `P2078.limits_of`; a child born in the window lies in the place of the window, a child born later does not
(`P2080.once`, `birth`, `inner_apart`); no child is born at a rational fraction, or the case is read from `cutTime`, as the cut is the last step before. Files: P2024Defs, P2024Place, P2079 (all), P2080, P1772, P1996Locate,
P2078Limits. Named steps: those of `P2079.Gap2_of`, S08.P5_11, I01.ChartsFromInput. -/
def Gap6 : Prop := OnSurfaces SweepPlace

/-- Who owns an entry (`SweepShare`; only places): entry i belongs to sweep number k exactly if it is no terminal and its limit cell lies in the whole piece of the sweep; and two sweeps with different numbers have different places. A block lists the
terminals first, then the children of all sweeps ranked by size (`P2079.sweep_rank`, `P1996.EntriesAt.swept`); a child of a sweep lies in its place, and the cell of a child of another sweep is not contained in it, since the
windows of two sweeps share no child (`P2079.windows_apart`) and cells of different children have disjoint interiors (`P2080.inner_apart`, `once`, `start_le`, `stop_le`); a sweep inside a child of another one is excluded by `PiecesDisjoint` (`MosaicPiece.Apart`), part of `Realized`. Different places: each window contains a child. An index
beyond the entries does not occur, as a sweep has infinitely many children. Files: P2024Defs, P2024Place, P2079 (all), P2080, P1996Defs, P1996Locate, P2078Limits. Named steps: those of `P2079.Gap2_of`, I01.ChartsFromInput. -/
def Gap7 : Prop := OnSurfaces SweepShare

/-- **The assembly.** -/
theorem Gap2_plan (g1 : CriticalFK.P2024.Gap1) (g2 : CriticalFK.P2024.Gap2) (g3 : CriticalFK.P2024.Gap3) (g4 : CriticalFK.P2024.Gap4) (g5 : CriticalFK.P2024.Gap5) (g6 : CriticalFK.P2024.Gap6) (g7 : CriticalFK.P2024.Gap7) :
    CriticalFK.P1998.Gap2 := by
  have walk : ∀ {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}, IsSurfaceBlocks κ x T F L → ∀ {A : Type} [MeasurableSpace A] {μ : Measure A}
      {q : A → Ω × MosaicMarks}, Measurable q → μ.map q ≪ x.primary.law.prod mosaicMarkLaw → ∀ᵐ i ∂μ, Walked (surfaceInput x (q i).1) := by
    intro κ Ω _ x T F L hx A _ μ q hq h
    exact ae_of_ae_map (p := fun s => Walked (surfaceInput x s.1)) hq.aemeasurable (h.ae_le (Measure.quasiMeasurePreserving_fst.ae (g3 g1 g2 κ Ω x hx.1)))
  constructor
  · intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy _ _ z a K U ha _ _ A _ μ q _ hq h1 h2 _
    filter_upwards [walk hx hq.fst h1, walk hy hq.snd h2, along g4 hx hq.fst h1, along g4 hy hq.snd h2, along g5 hx hq.fst h1, along g5 hy hq.snd h2] with i w w' p p' l l' e e' hp hn
    obtain ⟨hc, hc', -, hg, hg', -⟩ := id hp
    exact node_order ha hp hn w w' (p _ hc.1 hc.2.1 hg.1 _) (p' _ hc'.1 hc'.2.1 hg'.1 _) (l _ hc.1 hc.2.1 hg.1 _) (l' _ hc'.1 hc'.2.1 hg'.1 _) t
  · intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy _ _ z a K U ha _ _ A _ μ q _ hq h1 h2 _
    filter_upwards [walk hx hq.fst h1, walk hy hq.snd h2, along g6 hx hq.fst h1, along g6 hy hq.snd h2, along g7 hx hq.fst h1, along g7 hy hq.snd h2] with i w w' p p' l l' e e' hp hn
    obtain ⟨hc, hc', -, hg, hg', -⟩ := id hp
    exact sweep_order ha hp hn w w' (p _ hc.1 hc.2.1 hg.1 _) (p' _ hc'.1 hc'.2.1 hg'.1 _) (l _ hc.1 hc.2.1 hg.1 _) (l' _ hc'.1 hc'.2.1 hg'.1 _) t

end CriticalFK.P2024
