import CriticalFK.P560Main

/-! P560: plan for `I01.TreeChartRead` and `I01.TreeChartReconstruct`, and at once for `P594.Gap7` and `P594.Gap8`.

A *run* (`Run`, in `P560Runs`) is a sequence of realized finite charts at scales which tend to infinity whose trees tend to a fine tree and whose
cuts converge. `reached` (`P560Reach`): the pair (tree, cut) of an extraction, of random or exact size, lies almost surely in a Borel set of limits
of runs. A map which is injective on a Borel set has a Borel inverse there (`inverse_of_injOn`). So it is enough that the limits of two runs
which agree in the known coordinates agree in the others: no probability, no measurability, one sequence of finite maps at a time. -/
namespace CriticalFK.P560
open I01 P1163

/-- Two finite facts about a realized chart, no limits. Tiling: every
step of a named caller lies in a sweep, or after a terminal, or is designated or a bridge; in the last case the detached disk is tiny or a named
caller. Continuation: the entry of a terminal goes on with the route of its caller. Files as in `P1163Plan.lean`. -/
def Gap1 : Prop := Tiling ∧ Continuation

/-- Typical limit trees are fine, for random and exact size: the area of a node is the sum over its children; different callers have different
perimeters, except the two roots; the labels are as in `LabelFine`. Idea: areas, random size: `I01.L7_15_volume_actual` (P942 to P944). Everything
else is a null set statement about the limiting fan: prove it for the fan of S48, where children have independent scaled copies and continuous laws of
sizes and labels, and move it with `P1159.raw_has` and `P1159.exact_has` (as `Kind.nice` in `P560Reach`), `P1160.limit_null`,
`P1160.exact_bound`, `P1311.same_limit`; for areas with exact size `P1164Area.exact_ac_pair`. The three clauses of `Extra` are countable conditions on
coordinates, so D is Borel. This replaces `P1163.Gap3`. -/
def Gap2 : Prop := FineTrees

/-- Sources and durations stay away from zero. (a) Given the disk at the address a, the seed of its key is uniform
(`I01.L7_15_birth_keys_actual`, or directly: children are sorted by perimeter, so the address does not depend on the seed of the disk itself); exact
size has the same product law of the tape. So δ = ε works. (b) A sweep has a step, its two ends are different marks or jump times of the limiting route,
which differ almost surely; the time after the stop is the length of the route of the entry, by `Continuation`. Marks avoid jump times and the
lifetime: `P1160.quiet_ae`, `P1160.end_of`, `P1160.end_life`, `P1311Times`, `P1374.At`. -/
def Gap3 : Prop := Gap1 → Quality

/-- Reading the disks cut off by sweeps. Let l be a child of a node of t with perimeter s. The sweep number i owns the disk at l from some n on if
its limiting path in the axes has a jump of size s, and otherwise never from some n on: `P1159.owned_window`, `cut_step`, `matched_ev`; sizes
are different (`Extra.apart`); a jump cannot run to time 0, since the paths converge in J1. By `Run.long` and dense jumps (`Fine.nice`) each sweep owns
infinitely many disks. So the entry with rank r stands from some n on at a fixed address of t which depends on t and the axes only; its tree is the
subtree there (`subtree_finitePrimary`), its mode is read from the node (`Run.seeds`: fresh exactly if the source is positive). An index
without entry has the same junk value in both runs. -/
def Gap4 : Prop := ReadsEntries fun c b i => ¬ TermIndex c b i

/-- Reading the entries of terminals. The caller has a fixed address a in t (`Run.places`), read from the limits: a letter of the name is a rank among
jumps above a cutoff which is no size (`P1374.follow`; `Fine.good.free`). The stop time is the sum of the durations of the sweeps of the caller: by
`Tiling` and dense jumps no time of positive length lies outside of sweeps; a designated jump at the stop is before or after it by the code. By
`Continuation` the route of the entry is the route at a from the stop on, its children are the children of a cut off later, in the same
order, and its labels are those of a not yet cut off, moved by the side lengths. Sign and direction are those of a (`cutSign`); a stop at
`.start` gives the subtree itself. -/
def Gap5 : Prop := Gap1 → ReadsEntries TermIndex

/-- First node of a named branch: presence, sign, direction, source, duration, route. Idea: by `Tiling` and dense jumps the route of e is, in the order of
the code, the paths of its sweeps, its designated jumps, and the route of the entry of its terminal (`Continuation`); go back from the entry,
whose value at time 0 is known. Size of a designated jump: an axis or the perimeter of the named caller there (`Twin.below`); side of a face:
direction of the detached disk; side of a bridge: `transports` of the code. Sign and direction: mode of the terminal. Source: the axis of the
mark (birth, 0) of `chartMarkKeys` over the perimeter, or 0 if the mode or the code shows an inherited rim. The duration is the end of the jumps of
the route (`Fine.nice`). A named caller without steps has only a terminal at `.start` and is its own entry. -/
def Gap6 : Prop := Gap1 → Rebuilds (fun _ _ => True) fun T => (headOf T, pathOf T)

/-- Everything below the first node of a named branch, when its route is known. Idea: child number r is the one with the r-th largest perimeter among: the
entries of sweeps whose size is a jump of a sweep of e in the axes, the named callers one letter below e (`Twin.below`), and the children of the entry of
the terminal of e (`Continuation`). By `Tiling` these are all with a positive limit; by `Extra.apart` there are no ties, so the order
is fixed from some n on. The tree of each is known; new birth numbers by `subtree`. The survivor at the end is small (`P1159.survivor_small`).
Ranks of sweep entries as in `Gap4`. -/
def Gap7 : Prop := Gap1 → Rebuilds (fun T T' => pathOf T = pathOf T') childrenOf

/-- Labels of the first node of a named branch, when head, route and children are known. Idea: by `LabelFine` a label of e other than the target passes to
exactly one child which inherits, with the same number j. Its position in this child and the route at the jump time τ of the child give the distance
from the source along the rim, so its position in e (shifted by the source for a fresh caller). The jump time of the child is the only jump of its size.
The number of the target is the one which `callerMarkKeys` lists for an explored caller, its position is the initial left side length; for a caller
which is stopped at `.start` all labels are in the entry. All other labels have position 1. The order follows from the positions, which are different. -/
def Gap8 : Prop := Gap1 → Rebuilds (fun T T' => headOf T = headOf T' ∧ pathOf T = pathOf T' ∧ childrenOf T = childrenOf T') labelsOf

theorem readUnique_plan (h1 : Gap1) (h4 : Gap4) (h5 : Gap5) : ReadUnique :=
  fun _ hc _ _ _ _ _ _ _ _ _ r r' e => read_unique (h5 h1) h4 hc r r' e

theorem rebuildUnique_plan (h1 : Gap1) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) : RebuildUnique :=
  fun _ hc _ _ _ _ _ _ _ _ _ r r' => rebuild_unique (h6 h1) (h7 h1) (h8 h1) hc r r'

theorem TreeChartRead_plan (h1 : CriticalFK.P560.Gap1) (h2 : CriticalFK.P560.Gap2) (h3 : CriticalFK.P560.Gap3) (h4 : CriticalFK.P560.Gap4)
    (h5 : CriticalFK.P560.Gap5) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.TreeChartRead :=
  TreeChartRead_main k3 k4 k1 k2 h2 (h3 h1) (readUnique_plan h1 h4 h5)

theorem TreeChartReconstruct_plan (h1 : CriticalFK.P560.Gap1) (h2 : CriticalFK.P560.Gap2) (h3 : CriticalFK.P560.Gap3) (h6 : CriticalFK.P560.Gap6)
    (h7 : CriticalFK.P560.Gap7) (h8 : CriticalFK.P560.Gap8) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (k3 : CriticalFK.I01.ChartCutBorel) (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.TreeChartReconstruct :=
  TreeChartReconstruct_main k3 k4 k1 k2 h2 (h3 h1) (rebuildUnique_plan h1 h6 h7 h8)

/-- `P594.Gap7` (the target of P1163) from the same pieces. -/
theorem P594_Gap7_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (k1 : CriticalFK.S48.TreeExists)
    (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel) (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.PairReconstruct :=
  PairReconstruct_main k3 k4 k1 k2 h2 (h3 h1) (rebuildUnique_plan h1 h6 h7 h8)

/-- `P594.Gap8` from the same pieces. -/
theorem P594_Gap8_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (k1 : CriticalFK.S48.TreeExists)
    (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel) (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.PairRead :=
  PairRead_main k3 k4 k1 k2 h2 (h3 h1) (readUnique_plan h1 h4 h5)

end CriticalFK.P560
#print axioms CriticalFK.P560.TreeChartRead_plan
#print axioms CriticalFK.P560.TreeChartReconstruct_plan
#print axioms CriticalFK.P560.P594_Gap7_plan
#print axioms CriticalFK.P560.P594_Gap8_plan
