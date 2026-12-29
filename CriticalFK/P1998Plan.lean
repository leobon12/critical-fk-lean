import CriticalFK.P1998Entries
import CriticalFK.P1998Area
import CriticalFK.P1998Balls
import CriticalFK.P1998Special
import CriticalFK.P1772

/-! PLAN for `P1622.TwinEntries` (pieces 1 to 3) and `P1622.TwinBalls` (pieces 4 to 10). None uses another one.
`TwinEntries`: areas are proved (`P1998Area.areas_of`), and so is `P1624.Gap4` (P1772); the one-surface piece `P1624.Gap3` stays as it is.
`TwinBalls`: pieces 4 to 10 are `P1622.Gap1` to `Gap4`, `Gap6` to `Gap8` with two parameters more: the similarity w ↦ z + a w between the surfaces, and small balls in which the fields are not
compared. They CONTAIN the seven old pieces (`P1998Special`), so `TwinWeyl` follows too, and only the general texts have to be proved. Assembly: `P1995.balls_of_rooted`, `P1995.weyl_of_rooted`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1621 P1622 P1624 P598

/-- Lengths in twin blocks: (first half) the perimeters of all callers below the entries of y are those of x divided by t; (second half) the retained parts of rings (rows `.outer`, and chunk number
k of both blocks) likewise. The halves are independent; one lemma serves both: the critical boundary length on a rim, or on an arc of a loop, is a local function of the field near it, covariant
under conformal maps, with the factor exp c (S04.L4_5: `L4_5_boundary_critical`, `U4_3_intrinsic_version`). First half: every cell is a disk whose perimeter is this length (S07.P5_3, S07.P5_7;
S09.IntrinsicLengthCorrect for loops); the cell of y is the preimage of that of x and lies in a compact part of U (`TwinPieces`); an absent node has perimeter 0. Second half: the ring becomes
thin, so the limit place of a chunk is an arc of a loop, the same in both charts (`TwinPieces`, matched by its position, `SameLocal`); outer and inner lengths agree (`SliceBalance`); only the field
near the arc may be used. The passage from one surface to pairs is as in `P1998Area` (`P1624.along`). Files: P1998Defs, P1998Area, P1624Defs, P591Cut, P560Subtrees, P189Length,
I01DefsRingPanels, I01DefsPrimaryExtraction. Named steps: S04.L4_5, S07.P5_3, S07.P5_7, S08.P5_11, S09.IntrinsicLengthCorrect, I01.ChartsFromInput. -/
def Gap1 : Prop := OnTwins TwinPerimeters ∧ OnTwins TwinChunks

/-- Orders in twin blocks; no field is needed. (First half) the children of every caller below an entry are cut off in the same order in time and on the same sides in x and y. (Second half)
sweep number k of the two blocks cuts off the same entries, in the same order and on the same sides. The halves are independent; common idea: the trunk of a route is a simple curve
(`CompletedSimpleTrunk`), the places of the children fix it with its two ends, and it is not run backwards, since a negative child which keeps labels of the rim starts where the trunk closes it. A
swapped orientation would move source and target, which the names give as fractions of the rim: a null event. `IsRoute` fixes times and sides, as the sizes of the jumps are distinct. Sweeps: entry
i belongs to the sweep whose whole piece contains its cell (`PiecesDisjoint`), whole pieces agree by `TwinPieces`, the order is read from the parts `.inr (k,s,t)` of the sweep. The map w ↦ z + a w
keeps the orientation of the plane. Files: P1998Defs, P1624Defs, P701Defs, I01DefsActualSurface (`refinedCell`, `MosaicPiece.part`), P591Cut. Named steps: S07.P5_3 (`JumpGeometry`, `ExactContacts`,
`Polarity`), S07.P5_7, S08.P5_11, I01.ChartsFromInput. -/
def Gap2 : Prop := OnTwins TwinNodeOrder ∧ OnTwins TwinSweepOrder

/-- The other rows of twin blocks (row number k in both), when trees, sweeps and chunks are already converted. `.left`, `.right`: the end value of the path of the sweep; `.terminal`: the perimeter
of the root of the entry with the number of the terminal. `.transport`, `.threshold`: the shift between an interface of a piece and one of another piece of the SAME block, that is the signed
length between two base points on a common arc; both arcs lie in retained pieces, and the base points are ends of sweeps, ends of chunks or roots of terminals, so places, names and the converted
lengths fix the shift. For the terminal of an unexplored disk the root is read from the source inside the entry. New for twins: row k of e and row k of e' ask the same question after `localRow`
(`SameLocal`), that is about pieces with the same number in the two blocks. Files: P1998Defs, P1998Entries (`map_twin`), P1624Defs, I01DefsSlotChart (`transportValues`, `MosaicPiece.outputs`,
`inputs`), I01DefsChartCompiler (`compiledRow_correct`), P591Cut. Named steps: I01.L7_11, I01.ChartsFromInput, S07.P5_3, S08.P5_11. -/
def Gap3 : Prop := OnTwins TwinRows

/-- One exploration for two surfaces (`P1622.Gap1` with similarity and balls). For every n there are couplings Γ j over P j with `MovedEnds n`, without new null sets, and Borel sets B j which exhaust
the explored inputs of x, such that Γ j reaches almost every r in B j with almost every partner of its fields. B j: the root point, the sources and the first n ends of the first n callers of r lie
outside of the balls of radius ρ j, seen in x (the ends are not at the finitely many points of S almost surely, and ρ j → 0). Idea: given the fields, marked sphere and central loop of x and of y
have the class of `sphereMarkedLaw` (`K13.surface_class`; loops by counting measure, so covariant under similarities), so take the same central loop; J' given these has one law for both, up to the similarity
(`IsExploration.field`), take the same J'. Callers are matched by their regions (`Partner`; `K13.Names` gives the least number). On a rim the length of y is that of x times the density exp f/t outside of the
balls (`S14.BoundaryRemeasure`, proved in P320), f constant on U: callers inside O have the same law of ends; in V the targets have the same law in their order; finitely many callers cross from V to the
outside of O; for the first n ends the laws are equivalent off the balls (inside they may be singular). Files: P1998Rel, P1622Lift, K13Defs, K13OneLaw, P1853Ends, P1853Seen, P320. -/
def Gap4 : Prop := SharedMoves

/-- The first m addresses (`P1622.Gap2` with similarity and balls). If enough ends are shared, the first m addresses of the tree of x, seen through w ↦ z + a w (`reframe`), are addresses of the tree of
y with the same route on the sphere. Idea: induction over addresses with `K13.IsTour` (`Child`, `Names`): the visit of a has a caller and a goal, read from x alone; if both are below n, the branch
of y to this goal is the branch of x with another time (`P1864.branch_similar`: branches depend on J' up to the clock), so θ is the change of the clock, and the children are the same disks; only their
numbers, which are ranks by size, differ. The fields in the balls enter through sizes and times only, and θ is any increasing bijection. Order of labels: the lengths on one rim are increasing
functions of each other. n is the maximum of the numbers of callers, goals and labels which the first m addresses use, a Borel function of the exploration up to null sets (as in
`K13.determines_countable`). First step: `gaugeMap .marks` of `reframe z a v` is the old one followed by the inverse similarity (distinct marks, a ≠ 0). Files: P1998Rel, P1622Rel, K13Defs, P1853Tour,
P1853Pair, P1853Node, P1864. -/
def Gap5 : Prop := ∀ m : ℕ, FromMoved fun _ _ => Skeleton m

/-- Rings and passages in W (`P1622.Gap3` with similarity and balls). Those of x, seen through w ↦ z + a w, are those of y in the unit t. Idea: the loops of J' are the same; a caller which has a
passage in W lies in O, or crosses from V to the outside of O, or is one of finitely many large callers around V, which have numbers below n for n large (this fixes n). In each case the
route in W is the same: goals and targets in V agree in their order. The balls are outside of U, so in W the fields differ by a constant; the clock of a passage in W is the number of small jumps, read
from lengths in U, so times and lengths are divided by t (S14.WeightedJumpClock and S14.PositiveJumpClock, P320; `P1624.route_convert`). Children inside W are callers inside O, or cells of crossing
callers with targets in V: same trees up to the numbers of the labels (`normalTree`). Files: P1998Rel, P1622Rel, P598Tree, K13Defs, P1853Tour, P1864, P1863Size. Named steps: S10.L6_5, S11.P6_11. -/
def Gap6 : Prop := FromMoved fun t W => RoutesAgree t (points W)

/-- Remaining cells inside W (`P1622.Gap4` with similarity and balls). If what is left of a caller of x, seen through w ↦ z + a w, lies in W, it is what is left of a caller of y, with the same labels in
their order, lengths divided by t, areas by t², and the same trees below. Idea: as Gap6, but to the end of the route: a cell in W has only labels in V, their order is shared (`localTarget`), and by
recursion over addresses all callers in the cell are callers inside O with the same ends or cells of the same caller. Sizes of jumps have the common factor 1/t, so the numbers of children agree.
Lengths and areas are local functions of the field, covariant under w ↦ z + a w, with the factors exp f and exp 2f (S04.L4_5; for areas `P1769.match_places`). Files: P1998Rel, P1622Rel, P598Tree,
K13Defs, P1853Tour, P1853Pair, P1863Size, P1624Assembly (`node_ext`). Named steps: S04.L4_5, S11.C6_15. -/
def Gap7 : Prop := FromMoved fun t W => EndsAgree t (points W)

/-- Twins (`P1622.Gap6` with similarity and balls). A good chart e of x, with its block seen through w ↦ z + a w, uses finitely many addresses and labels, say below m. Over inputs which are linked up
to m there are charts e' of y, with marks which have a density, of the same local type and with corresponding whole pieces in the block. The fields and the balls play no part: only `skeleton`,
`routes`, `ends` of the link are used. Idea: request by request, take φ a for the address a; a child is selected by face, cutoff and rank, so choose in y a cutoff between two sizes and the right rank
(countably many codes e', hence no measurable choice is needed: cut Γ into countably many parts). Cuts of the pieces of the block go to the times of `SamePassage` (in W the change of time is a shift in
the unit t, so the marks keep a density); the other cuts need only the right order, an open set of marks. The rows are read from the order of cuts, labels and arcs, so lattice and layout are the
same (`SameLocal`; moved cutoffs: `P887.moveCode`, `P887.same_refl`). Stable charts of y: `P551.ChartCodeStabilizes_of`. Files: P1998Rel, P1622Rel, P887Twins, P551, P591Cut, P598Reading,
I01DefsChartCuts. Named steps: I01.ChartsFromInput, I01.L7_11. -/
def Gap8 : Prop := MovedTwins

/-- Places of twins (`P1622.Gap7` with similarity and balls): every refined piece of y is the preimage of that of x under w ↦ z + a w, and lies in the closure of W. Only the trees of the link are used.
Idea: whole piece k is a passage, a part of a ring, or a remaining cell. The passage of y with this set is the partner of the passage of x in `SamePassage` (a simple curve; it is not run backwards,
`S07.P5_3`), the change of time is a shift in the unit t, so equal fractions give equal parts; equal lengths of arcs on a ring; the entries of the block are the children of its sweeps, ordered by
size, and the terminals; below an entry the trees and places agree by `SameChild`, `SameEnd`. The limits of the finite pieces are those of the trees as in P591Cut. A part lies in the closed whole
piece, and that lies in W by `PlacesInside`. Files: P1998Rel, P1622Rel, P598Tree, P591Cut, P1624Defs, I01DefsActualSurface (`refinedCell`). Named steps: I01.ChartsFromInput, S07.P5_3. -/
def Gap9 : Prop := MovedPlaces

/-- Names of twins (`P1622.Gap8` with similarity and balls): the entries of the two blocks have the same modes, and the trees below them the same signs, sources and labels. Only the trees of the
link are used. Idea: as in Gap9 entry i of x and entry i of y are partners: a child in a passage (`KidMatch`, `SameChild`: equal modes and trees after `normalMode`, `normalTree`) or a remaining
cell (`SameEnd`: sources, labels in their order `kept`). `entryData` numbers the labels inside the entry, so the numbers which the labels had in the whole tree drop out, and `nodeNames` forgets
lengths, areas and times. Files: P1998Rel, P1622Rel, P598Tree, P591Cut, P560Subtrees, I01DefsBlockSamples (`entryData`). Named steps: I01.ChartsFromInput, S08.P5_11. -/
def Gap10 : Prop := MovedNames

/-- **Entries of twins** from three new pieces, the one-surface piece `P1624.Gap3`, and the named steps of the areas. -/
theorem TwinEntries_plan (g1 : CriticalFK.P1998.Gap1) (g2 : CriticalFK.P1998.Gap2) (g3 : CriticalFK.P1998.Gap3) (h3 : CriticalFK.P1624.Gap3)
    (s1 : CriticalFK.S48.TreeExists) (s2 : CriticalFK.S48.FanTheorem) (s3 : CriticalFK.S02.T1_1) (s4 : CriticalFK.S08.P5_9) (s5 : CriticalFK.S43.WholePlane)
    (s6 : CriticalFK.S43.WholePlaneMobius) : CriticalFK.P1622.TwinEntries := by
  obtain ⟨C, G, h3⟩ := h3
  obtain ⟨C', h4⟩ := P1772.Gap4_of s1 s2
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A _ μ q hμ hq h1 h2 hf
  filter_upwards [areas_of s1 s2 s3 s4 s5 s6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g1.1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g1.2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g2.1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g2.2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    along h3 hx hq.fst h1, along h3 hy hq.snd h2, along h4 hx hq.fst h1, along h4 hy hq.snd h2]
    with i e1 e2 e3 e4 e5 e6 n n' s s' e e' hp hn
  obtain ⟨⟨hc, hR, -⟩, ⟨hc', hR', -⟩, hl, hg, hg', -⟩ := id hp
  exact values_of ht hl hn (e1 e e' hp hn) (e2 e e' hp hn) (n e.1 hc hR hg.1 e.2) (n' e'.1 hc' hR' hg'.1 e'.2) (e4 e e' hp hn)
    (s e.1 hc hR hg.1 e.2) (s' e'.1 hc' hR' hg'.1 e'.2) (e5 e e' hp hn) (e3 e e' hp hn) (e6 e e' hp hn)


end CriticalFK.P1998
#print axioms CriticalFK.P1998.TwinEntries_plan
