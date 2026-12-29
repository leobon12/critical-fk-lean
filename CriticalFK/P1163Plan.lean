import CriticalFK.P1163Gaps

/-! P1163: plan for `P594.Gap7`. The tree is the pair of branches of the two central callers.
By induction over the callers named by the chart (from the leaves) the branch of a caller e is
read from the cut and the branches of the named callers below e, one coordinate at a time;
the area follows from the children. Tools for the limits: `common_of_samples`, `weakLimit_acc`,
`common_of_relation` in `P1163Soft.lean`: it is enough that along good finite samples of either
source the limit of the cuts determines the limit of the coordinate. -/
namespace CriticalFK.P1163

/-- The steps of one named caller, a finite statement: each step is in a sweep, or after a terminal, or
designated or a bridge; in the last case the detached disk has few triangles or is a named caller. Idea: a
flag of the step or of the detached disk lies in some piece (cover clause of `finiteMosaicAdmissible`);
`PiecesDisjoint` excludes the pieces of the callers above e, the clause on names makes the prefix of the
address of this piece equal to e; the next letter names the detached disk. Files: `P865Nest`, `P865Birth`,
`P872Owner`, `P1484Run` (`step_cover`, `state_cover`), `P874Level`. -/
def Gap1 : Prop := Tiling

/-- The entry of a terminal goes on with the route of its caller, a finite statement: same target, same
remaining steps and frames, and the detached callers have the same trees. Idea: the entry has the same disk with
the active slot as root; a peeling event depends on the disk only through its darts and the active slot
(`ActiveModel`), and the detached disk is rooted by the event itself. Labels which are gone never come back.
Files: `P1291Entry` (`rerootAt_located`, `mosaic_good`), `P952Law` (`event_transfer`, `nextPeel_same`),
`P73BridgeRigidity`, `P73FaceRingUnique`, `P1340Entry`. -/
def Gap2 : Prop := Continuation

/-- Sizes in the limit tree, for random size and for n edges: perimeters of different callers are different
(except the two roots), they are no cutoffs, the children become small, areas add up. Idea: the free part of the
area clause is `I01.L7_15_volume_actual` (P942 to P944); the same estimates hold for exact sizes, where laws of a
part of the tree are absolutely continuous (P594 Gap2, `P1162Finite`, `P1164Area.exact_ac_pair`). Distinct
sizes: jumps of the limiting route have a density given the past (S08, S09.P5_17). -/
def Gap3 : Prop := Sizes

/-- Each caller named by the chart stands at a fixed address of the primary tree from some size on, and the
address of a child is a child of the address. Idea: a letter selects the r-th step above a cutoff; by `Sizes` no limit
size is a cutoff and only finitely many children are larger; `PrimaryRequests` finds the step of each of
them, and the chronological order of these finitely many steps is constant from some size on, since the jump times
of the limiting route are different. Induct on the name. Files: `P873Outline` (`Follows`,
`mosaicCaller_child`), `P874Names`, `P1311Times`. -/
def Gap4 : Prop := Sizes → Placed

/-- Presence, sign, direction, source and duration of the first node of a branch. Idea: the caller has a
terminal; its mode has the original sign and direction (`terminalSign`). Duration: sum of the elapsed times of the
sweeps and the duration of the entry. Perimeter: the one of the entry minus the changes over sweeps and
designated jumps; source: the axis of the mark (birth,0) of `chartMarkKeys` divided by it. A caller with only a
terminal at `.start` is its own entry. Pass to the limit with `common_of_samples`. -/
def Gap5 : Prop := Tiling → Continuation → Sizes → Placed → ReadsBranch headOf

/-- The route of the first node of a branch. Idea: between the marks the route is the path of a sweep from the axes,
after the stop the route of the entry; go back from the entry. The size of a designated jump is an axis or
the perimeter of the detached caller; the side of a face is the direction of the detached disk; the side
of a bridge is fixed by the code: `transports` of the output port (left or right) of the sweep before it to the
pieces below the detached caller is not empty on exactly one side. Limits are taken in the local J1 topology at
times which are no jumps. -/
def Gap6 : Prop := Tiling → Continuation → Sizes → Placed → ReadsBranch pathOf

/-- Positions and order of the target labels of the first node. Idea: a label of the caller stays on the rim of
the terminal or passes to exactly one detached disk of a bridge, with the same number j (`detachedCaller` keeps
pool and rim); its position there and the route up to this time give the level of the slot and so its position
at the start, turned by the source for a fresh caller. A label seen nowhere has left the rim before: position 1.
Order: from the positions, which are different. The route and the source may be used. -/
def Gap7 : Prop := Tiling → Continuation → Sizes → Placed → ReadsBranch headOf → ReadsBranch pathOf →
  ReadsBranch labelsOf

/-- Everything below the first node. Idea: child number r is the r-th largest among the entries of the sweeps of the caller,
the designated named callers and the children of the entry of its terminal; by `Sizes` there are no ties.
Nuisance entries know their piece (`nuisanceEntry`). In a block the terminals come first; an entry of a
sweep belongs to the sweep whose path in the axes has a jump of its size (`RingBalance` for faces). The survivor at
the end of the route is small, so its rank goes to infinity. `callerTree` below a child is the entry
tree with new birth numbers (`subtree`). The route may be used. -/
def Gap8 : Prop := Tiling → Continuation → Sizes → Placed → ReadsBranch pathOf → ReadsBranch childrenOf

theorem Gap7_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (h8 : Gap8) : CriticalFK.P594.Gap7 :=
  have hp := h4 h3
  have hh := h5 h1 h2 h3 hp
  have hr := h6 h1 h2 h3 hp
  reconstruct_of (branch_common h3 hp hh hr (h7 h1 h2 h3 hp hh hr) (h8 h1 h2 h3 hp hr))

#print axioms Gap7_plan
end CriticalFK.P1163
