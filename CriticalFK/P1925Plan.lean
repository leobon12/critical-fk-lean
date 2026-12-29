import CriticalFK.P1925Glue
import CriticalFK.P1925Words
import CriticalFK.P1925Regroup
import CriticalFK.P1925Cells

/-! P1925. **THE PLAN FOR `H22.Gap7`**, the sum over the hidden data. Proved: the gluing (`P1925Glue.glue`: from a neighbourhood of each typical scale to one
open set of full measure) the counting (`P1925Words.wordSums`, `P1925Regroup.regroup`) and the cells (`P1925Cells.cells`:
Cells of the rims, from Gaps 1, 4, 5, 6, 7). Words: a reader is a caller on which a request works, a loose caller is kept whole and inherits a list; `Good`: a typical
chart with given key, marks and sides of the jumps; `May x b a v`: a may take the slot number v of the rim of its birth b. All in `P1925Defs`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1925

/-- THE SIDES FIX THE KIND. Two charts with keys near one typical scale and equal sides have equal ranks, births, order of cuts and matching of
children (`P1893.SameKind`). By contradiction with two sequences → s. The order of the pieces is syntax (go back from the terminal: `Tight`, `Linked`, `NoGap`; `P1923.Gap5`,
`P1921Shape.covered`); two bridges at one step have equal sizes, excluded by `Generic.sizes`. Matching and ranks: the numbers of large jumps
in the sweeps are locally constant (`Generic.leaps`; `P1923.Gap3`, `P1923.Matching`), for the cutoffs of the requests in the unit P in the same way;
ranks of other requests are 0 (`marksHaveShape`). Birth of a loose caller: it inherits iff the parent has old slots on the part cut off, a comparison of a
bridge size with a side minimum: no relation at s. Births of readers: `P1923.birth_name`. `P1893.Settle` may not be used before the kind is known. -/
def Gap1 : Prop := OneKind

/-- ONE KEY, ALL MARKS. By `OneKind` with j = j' the ranks agree. Every mark stands at a sum of recorded durations or
outer counts (`P1752.clock_place`, `ring_place`), and which ones is syntax; so x and y have equal spots, the marks m' respect the spots of x (`P1752.Respects`, `spot_floor` for y), and
`P1752.realized_same`, `key_same` carry the chart x over to m' with all its pieces (`pieces_same`); `Draft` reads the pieces only. If the sides agree too, the first
steps of all pieces agree (sweeps have recorded lengths, jumps have length one), so the layout; the rim of a birth is the ring of palmBlue or palmRed, a bridge
coordinate, or a sum of inner counts, which are outer counts plus discrepancies of the key (`P1921Equal.size`, `P1923.Gap7`). -/
def Gap2 : Prop := OneKind → OneKey

/-- THE SAME SIDES OCCUR EVERYWHERE NEAR s. For charts whose marks lie before the end of their ring (`H22.IsProper`): repeat the proof of `P1893Main.twin_charts` and
keep `SameKind` of `TwinDrafts` in the conclusion (its field `side` gives equal sides). NEW is the case of a mark at the very end of a ring, u = 1, which
`TwinDrafts` leaves out: by `Linked` and the covering of the rings no slice begins at this mark, it stands for `.stop`; which marks are of this kind is
syntax. The blueprint is the one of `P1893.Gap7` with u' = 1 at these marks. -/
def Gap3 : Prop := P1893.Build → P1893.Order → P1893.Settle → P1893.TwinDrafts → P1893.Relist → P1893.Matched → P1893.PortsSettle →
  P1893.TransportsSettle → SidesOccur

/-- ROUGH PLACES ARE FORMS OF THE SCALES. The places where something ends on the rim of a birth b (`Rough`) are readings in the sense of `P1893.Seen`: rim length,
source, targets of readers, side minima between cuts, cuts of rings, moved to b by a shift (`P965.Mark`; the arcs of `P1647`, `P1648`, `P1649Arc`, `Arcs`). For charts of one kind (`OneKind`) each of them is
one fixed integer combination of first coordinates, minima of raw words and inner numbers, plus O(P^(3/4)); so over P it is near to a fixed form in s.1 and `P1893.runMin`, as
in the proof of `P1893.Gap6`. At a typical s a side does not take its minimum at the end of a sweep (`Generic.sizes`, `leaps`): this is an
open condition, and there `runMin` is continuous. Two forms are identical or differ at s (`Generic.sizes`): merge the identical ones, sort, make V small. Eligible slots of a
loose caller: their number is a form with the coordinate of its bridge, so not 0 at s. If no such chart exists near s take e b i = i. -/
def Gap4 : Prop := OneKind → RoughNear

/-- FEW ARCS IN ONE DIRECTION. A sweep creates on each side a stack of consecutive slots; a slice of a ring creates consecutive slots; later steps
remove slots at the active end only, a bridge cuts off consecutive slots (`P965.Mark.born_left`, `born_right`: places move by a shift, upwards on both sides). So a created interface
meets the boundary of a later caller in at most a bounded number of arcs (one more at the root of a ring and at the origin of its numbers), and along each arc the index moves by one, in the
direction which interface and side prescribe. Disks of different callers have different slots (`P865.Adm.apart`), so inputs of others do not count.
Tools: `P1649Slots` (`labels_sorted`, `old_state`, `side_new`), `P1649Child.child_rel`, `P1648New`, `P1648Outer`. -/
def Gap5 : Prop := ArcsBounded

/-- THE CODE OVER SMOOTH PLACES. When the target of a loose caller moves inside a smooth stretch, its two interfaces (`P1893.wholeInputs`: from the active
slot to the target, and the other side; both are counted from the active slot) gain or lose slots at the target end only. (1) `portSignature`: the ends of all other interfaces are rough, so they keep their side and order.
(2) `transportValues`: on an arc in the direction of `FewArcs` the value is constant, so the set of values, their order and signs stay as long as each arc keeps a slot. (3) `transportReversed`: the right
direction has at most C + 2 values on the arc and its companions, the wrong one gets a new value at every slot of a stretch longer than C' > 2 C + 4: the choice does not flip. (4) `rows` read
only (2) and (3). Move one loose caller at a time; interfaces of different loose callers have no slot in common. -/
def Gap6 : Prop := Smooth

/-- PLACES OFF A COUNTABLE SET ARE SETTLED. For one sequence (Q, M, X) of charts → s the readings `P1893.Seen` have countably many germs (induction over the constructors: `up`, `slice`, `inner`
determine their numbers from some index on), and by `Settle` (kinds: `OneKind`) each is constant or has a limit in units of Q. The limits must not depend on the sequence: two sequences in turn (`P1893.inter`) are again one
(`Approach.mix`, `alike_mix`). N = these limits, those moved from a loose caller to its birth included. If the claim failed for θ, there were charts x_i, y_i → s with different answers; write the targets ⌊θ Q⌋ on
the tapes (`Relist`; admissible by `TargetsKnown`), mix the two sequences: ⌊θ Q⌋ - reading → ±∞, so `LooseSharp` holds, and `P1893.code_settles` says that the codes agree from some index on. For
`May`: the eligible slots are intervals between readings. -/
def Gap7 : Prop := OneKind → TargetsKnown → P1893.Settle → P1893.Relist → P1893.PortsSettle → P1893.TransportsSettle → PlacesFixed

/-- TARGETS ARE SYNTAX. `index`: the marks of the code are the list of the pairs (birth, 0), (birth, index + 1) over the requests (`P1598.marks_eq`), and different readers of one list take
different entries, since a disk which is cut off by a bridge never contains the target of the caller which it leaves (`P1923.birth_name`, `P1598.birth_data`). `apart`: the same reason. `count`: the
entries (b, i + 1) of the marks, without repetition. `own`: unfold `pool`, `poolLen`; the index is the first eligible entry (`Nat.find`), it exists since the tape is dense (`P1920.Aimed`); labels of a rim are
different (`P1921Index.disk_inj`). `code`: with its own targets `P1893.ifaceWith` is `chartInterface`. `same`: `birthMarkValue` is a first coordinate of the key (`P1921Back.mark` backwards). -/
def Gap8 : Prop := TargetsKnown

/-- THE SUM. Fix s. (1) Finitely many sides σ (`P1893.side_small`); `hiddenSum` is the sum over σ of the sums over the pools, since the layout is fixed (`OneKey`); from live to typical charts by `P1893.draft_of`, `full_of`, back by
`live_of` (`Mass`). By `SidesOccur` and `OneKey` either all marks of `markCell` at all keys near s have a chart with the sides σ, or none has. (2) Births are fixed (`OneKind`). A pool is given by its entries at the
places which no reader takes (`Targets.count`, `same`): its free word; letter = cell, or `none` within δ of an end. L = words of tuples of lists such that, by the letters, each reader d finds nothing before the
entry f d, each loose caller finds a cell of E a, the list ends with the last target, and R holds. Then: own lists without `none` have words in L (`Targets.own`, `code`, `CellsFixed`), and each filling of a word of L
occurs (`Relist`, applied to one chart x). (3) `regroup` and `wordSums` (both proved) with p b i = (e b (i+1) - e b i) / e b (n b): F = sum over σ of the sum of `wordMass p` over L, continuous on V; words with `none` have small mass. Words are `Late`:
beyond all f d only a loose caller waits, and E a is not empty. -/
def Gap9 : Prop := OneKind → OneKey → SidesOccur → CellsFixed → TargetsKnown → P1893.Relist → P1893.Mass → LocalSum

/-- **THE PLAN.** The gaps of `P1893` are pieces of the plan for the surgery on maps; its fourth gap is not used. -/
theorem Gap7_plan (h1 : CriticalFK.P1925.Gap1) (h2 : CriticalFK.P1925.Gap2) (h3 : CriticalFK.P1925.Gap3) (h4 : CriticalFK.P1925.Gap4)
    (h5 : CriticalFK.P1925.Gap5) (h6 : CriticalFK.P1925.Gap6) (h7 : CriticalFK.P1925.Gap7) (h8 : CriticalFK.P1925.Gap8)
    (h9 : CriticalFK.P1925.Gap9)
    (s1 : CriticalFK.P1893.Gap1) (s2 : CriticalFK.P1893.Gap2) (s3 : CriticalFK.P1893.Gap3) (s5 : CriticalFK.P1893.Gap5)
    (s6 : CriticalFK.P1893.Gap6) (s7 : CriticalFK.P1893.Gap7) (s8 : CriticalFK.P1893.Gap8) (s9 : CriticalFK.P1893.Gap9)
    (s10 : CriticalFK.P1893.Gap10) : CriticalFK.H22.Gap7 :=
  glue (h9 h1 (h2 h1) (h3 s1 s3 s6 (s7 s1 s3 s6) s2.2 (s8 s2.2) s9 s10) (cells h1 (h4 h1) h5 h6 (h7 h1 h8 s6 s2.2 s9 s10)) h8 s2.2 s2.1) s5

end CriticalFK.P1925
#print axioms CriticalFK.P1925.Gap7_plan
