import CriticalFK.P1624Assembly
import CriticalFK.P701Plan

/-! PLAN for `P701.Gap5` (`EntriesFromPlaces`): eight pieces. Proved here and in `P1624Route`, `P1624Assembly`: a route is
fixed by the perimeters, signs, order and sides of the disks which it cuts off, and changes by `convertPath t` when the
perimeters are divided by t (`route_convert`); hence trees, sweeps, rows and `SameEntries` (`entries_of`), and the passage from
almost all charts of one surface to a pair (`along`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1624
open I01 P701

/-- Areas. If the places agree under w ↦ z + a w and the field of y on U is that of x with its coordinate change minus
log t, then the areas of all callers below the entries of y are those of x divided by t². Idea: for one surface the area
of a node is the critical area measure of `realMarks` on the limit place of its refined piece (`refineCode r = .inl (i,a)`):
weak convergence of `placedArea` with `pairAreaUnit` (`SpatialComparison`), and the frontier of a limit cell has area zero.
That measure is a local function of the field with the factor exp 2c (S04.L4_5: `L4_5_bulk`; S01.criticalChaos), so the
two measures on U agree up to t² almost surely, on ALL closed sets in the compact part C of U. Files: P1624Defs, P701Defs
(`SamePieces`), P591Cut (`cut_eq`), P560Subtrees, P616Area, P617Area. Named steps: S08.P5_9, S09.P5_17, S04.L4_5,
I01.ChartsFromInput. Independent of the other pieces. -/
def Gap1 : Prop := OnPairs SameAreas

/-- Perimeters of all callers below the entries: those of y are those of x divided by t. Idea: every cell of the tree is a
disk with simple boundary whose perimeter is the critical boundary length of the field inside it (S07.P5_3, S07.P5_7: law
of the cut disks; S09.IntrinsicLengthCorrect for loops). This length is a local function of the field near the rim, covariant
under conformal maps, with the factor exp c (S04.L4_5: `L4_5_boundary_critical`, `U4_3_intrinsic_version`). The cell of y is
the preimage of the cell of x and lies in a compact part of U (`SamePieces`), so the two lengths have the ratio t. An absent
node has perimeter 0 on both sides. Prove it for one chart, entry and address (countably many). Files: P1624Defs, P591Cut,
P560Subtrees, P189Length. Named steps: S04.L4_5, S07.P5_3, S07.P5_7, S08.P5_11, S09.IntrinsicLengthCorrect,
I01.ChartsFromInput. -/
def Gap2 : Prop := OnPairs SamePerimeters

/-- One surface: every caller below an entry is a route in the sense of `IsRoute` with its children a ++ [k], and its first
two lengths are its perimeter times a fixed function G of its names. Idea: the limit path is a corner path (S07.P5_3); its
jumps are the perimeters of the cut disks (`MatchedJumps`), dense, of distinct sizes, none at the end, where the path tends
to 0 (`CornerRegular`). Up to a time before the end it has a density with respect to a symmetric Cauchy pair: this gives the
clock (`IntrinsicClock`, but for real ε → 0, not only for powers of 1/2) and the compensated sum of the jumps, without
drift. G: by `frameAt` the right length is the fraction from the target to the source; the target is the first label on the
rim which is not the source; `normalTree` keeps the order of the labels. Files: P1624Defs, P471IntrinsicClock, P560Subtrees,
P591Cut. Named steps: S07.P5_3, S08.P5_11, I01.D7_1, I01.ChartsFromInput. -/
def Gap3 : Prop := ∃ C G, OnSurfaces (NodesAreRoutes C G)

/-- One surface: every sweep of the block is a route in the sense of `IsRoute`, with the entries of the block which it cuts
off (`sweepOwn`), its duration, and its path of increments, which starts at 0. Idea: a sweep is a piece of the route of a
caller between two cuts (marks, or just before or after a designated jump); the ranks of the cut disks are constant from
some size on, since their limit perimeters are distinct (`P591.Gap2` describes this). Clock and compensated sums on a time
interval are differences of those of the whole route, which is absolutely continuous to a symmetric Cauchy pair before
its end. Files: P1624Defs, I01DefsBlockAtoms (`actualSweep`), I01DefsBlockReadouts (`blockDisks`), P591Cut,
P471IntrinsicClock. Named steps: S07.P5_3, S08.P5_11, I01.D7_1, I01.ChartsFromInput. -/
def Gap4 : Prop := ∃ C, OnSurfaces (SweepsAreRoutes C)

/-- If places and names of the block agree, the children of every caller below an entry are cut off in the same order in
time and on the same sides. No field is needed. Idea: the trunk of a route is a simple curve (`CompletedSimpleTrunk`) and
the closure of the small children, so the cells of all children fix it as a set with its two end points. It is not run
backwards: a negative child which keeps labels of the rim starts at the point where the trunk closes it, and its own
trunk, read from its descendants, starts there; for the reversed trunk this would be the other end point. A swapped
orientation (colour) would move source and target, which the names give as fractions of the rim: a null event. `IsRoute`
fixes times and sides, because the sizes of the jumps are distinct. Files: P1624Defs, P701Defs. Named steps: S07.P5_3
(`JumpGeometry`, `ExactContacts`, `Polarity`), S07.P5_7, S08.P5_11, I01.ChartsFromInput. -/
def Gap5 : Prop := OnPairs SameNodeOrder

/-- The same for the sweeps of the block: equal places and names give the same entries for each sweep, the same order in time
and the same sides. No field is needed. Idea: entry i belongs to the sweep whose whole piece contains its cell (pieces have
disjoint interiors, `PiecesDisjoint`), and whole pieces agree. The order is read from the parts `.inr (k,s,t)` of the sweep
between rational fractions of its duration: entry i comes before the fraction t if and only if its cell lies in the part
from 0 to t. The side follows from the orientation of the plane, which w ↦ z + a w keeps; a swapped colour is excluded by
the sources inside the entries (fractions of the rim from the point where the entry is attached). Files: P1624Defs, P701Defs,
I01DefsActualSurface (`refinedCell`, `MosaicPiece.part`), P591Cut. Named steps: S07.P5_3, S08.P5_11, I01.ChartsFromInput. -/
def Gap6 : Prop := OnPairs SameSweepOrder

/-- The retained parts of rings: the limit of the number of outer bases over P is divided by t. Idea: the ring becomes thin,
so the limit place of such a piece is an arc of a loop, equal on both surfaces and inside U; the row is the length of this
arc. Outer and inner lengths agree (`SliceBalance`), so it is the boundary length of the field on an arc of the loop, a
local function of the field with the factor exp c (S04.L4_5: `L4_5_boundary_critical`). Only the field near the arc may be
used: the disk inside the loop need not lie in U. The row `.outer j` compiles to the first coordinate of the chunk
(`compiledRow_correct`). Files: P1624Defs, I01DefsRingPanels, I01DefsPrimaryExtraction (`SliceBalance`, `RingMesh`), P591Cut.
Named steps: S04.L4_5, S09.IntrinsicLengthCorrect, S07.P5_3, I01.ChartsFromInput. -/
def Gap7 : Prop := OnPairs SameChunks

/-- The other rows of the block, when trees, sweeps and chunks are already converted. `.left`, `.right`: the end value of the
path of the sweep; `.terminal`: the perimeter of the root of the entry with the number of the terminal. `.transport`,
`.threshold`: the shift between an interface of a piece and one of another piece of the SAME block, that is the signed
length between two base points on a common arc; both arcs lie in retained pieces, and the base points are ends of sweeps, ends
of chunks or roots of terminals, so places, names and the converted lengths fix the shift. For the terminal of an unexplored
disk the root is read from the source inside the entry. Files: P1624Defs, I01DefsSlotChart (`transportValues`,
`MosaicPiece.outputs`, `inputs`), I01DefsChartCompiler (`compiledRow_correct`), P591Cut. Named steps: I01.L7_11,
I01.ChartsFromInput, S07.P5_3, S08.P5_11. -/
def Gap8 : Prop := OnPairs SameRows

theorem Gap5_plan (g1 : CriticalFK.P1624.Gap1) (g2 : CriticalFK.P1624.Gap2) (g3 : CriticalFK.P1624.Gap3)
    (g4 : CriticalFK.P1624.Gap4) (g5 : CriticalFK.P1624.Gap5) (g6 : CriticalFK.P1624.Gap6)
    (g7 : CriticalFK.P1624.Gap7) (g8 : CriticalFK.P1624.Gap8) : CriticalFK.P701.Gap5 := by
  obtain ⟨C, G, g3⟩ := g3
  obtain ⟨C', g4⟩ := g4
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A _ μ q hμ hq h1 h2 hf
  filter_upwards [g1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g7 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g8 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    along g3 hx hq.fst h1, along g3 hy hq.snd h2, along g4 hx hq.fst h1, along g4 hy hq.snd h2]
    with i e1 e2 e5 e6 e7 e8 n n' s s' c b hp hn
  obtain ⟨hc, hc', hg, hg', -⟩ := id hp
  exact entries_of ht hn (e1 c b hp hn) (e2 c b hp hn) (n c hc hc' hg.1 b) (n' c hc hc' hg'.1 b) (e5 c b hp hn)
    (s c hc hc' hg.1 b) (s' c hc hc' hg'.1 b) (e6 c b hp hn) (e7 c b hp hn) (e8 c b hp hn)

end CriticalFK.P1624
