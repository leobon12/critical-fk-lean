import CriticalFK.P1553Glue

/-! P1553: PLAN for `K13.Gap8` (ends). It follows from the eight gaps of P1552 (`P1552Plan`), the named step `I01.FieldInputMeasurable`, and the four gaps below. An end is the arc of one
branch from a time to its target, when all that is left of the cell lies in P. Words: `P1552Defs` (`Tour`, `track`, `side`, `jump`, `piece`, `life`, `Covers`, `Look`, `Mates`) and
`P1553Defs` (`remnant`: closed union of the later pieces; `aim`: a target on the sphere; `rimSpot`: signed distance of a target from the goal along the rim, while it is still there).
Gaps 2 to 4 may assume `Good` and `Finish` for both copies, W any window inside U, P in W and inside a CONNECTED window O inside U. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552

/-- FINISH. What the branches of the callers do at their end, for almost every exploration. Start with `P1860.nice_ae` (`NiceFan`, for all callers with `K13.Met`): `finite` is `NiceRun.dies`; `arrives` and
the case i = j of `avoids` are `NiceRun.trunk` (`S07.CompletedSimpleTrunk`: simple up to and with the target); `pinch` is `NiceRun.root`; `apart` is `NiceFan.left`, `right` with
`P1860.arc_turn` (a target on both sides of the goal is the goal). `positive`, `zero`: `S07.CornerRegular` (`S07StatementsLifetime`, `S44StatementsNest`), moved to all callers by `P1860.branches_run`,
as is every sure property of one cut. `avoids` for i ≠ j and `below`: the target i is uniform and independent of the branch to j (`IsExploration.fresh`); the trunk meets the rim in a set of length 0, and
the running infimum of a side has one value at a time (countably many values matter: rational times). `starts`: the goal of a child lies on the piece, so its branch lives longer. `joined`, `around`,
`whole`: jumps are dense (`P472.jumps_dense`), small pieces have small diameter and touch the trunk (`pinch`), and the pieces fill the cell up to area 0, so the remnant is the closure of the remaining
domain, which is connected. Extreme cases tested by hand: u = 0, i = j (height 0). -/
def Gap1 : Prop := Typical Finish

/-- ARRIVALS. Finitely many classes; in one class a route of D whose remaining cell lies in P has ONE mate in the other copy, which serves for all later times and runs to the same target. It is the
sister of `P1552.Gap4` (`Curves`), and the same proof should give both: there the end of the route is a point z, here a target. The target j is a point of the rim in P, so it is a local target. A caller inside O
is the same in both copies, with the same source and list (`K13.SameLocal`, third clause): take k = j. A caller n which crosses O has a partner m with the same look and the same ordered list
`localTarget` in P (fourth clause, V = P); k is the target with the same local number. The function (local target) ↦ (past of its route in O) is one of finitely many (S11.P6_14, P6_14_refinement,
`S11.C6_15_future`): divide the classes by the set of the (pattern, function) which the visited callers realize. After the time u the remaining cell lies in P, so nothing outside O matters any more. As in
`P1552.Gap4` pass to our law through `S11.U6_localVersions_atoms`. NOT needed: `S11.U6_birthAttachments`. -/
def Gap2 : Prop := Settled (Given (fun _ _ _ _ _ _ _ => True) fun _ => Arrivals)

/-- RIMS. If two branches are the same from the times u, γ on (`Together`: same tracks, sides, remaining cell in P, goal and ordered list of targets in P), then the targets which are still on the rim are the
same, in the same order and at the same distances from the goal. A target is still there exactly if it lies on the remnant (up to its two end points on the rim, which no target hits; `Finish.below`), and
the remnants are equal sets inside P; so the lists are the same part of the list `localTarget`. The distance is the length of the arc of the rim between target and goal; this arc lies on the remnant,
so in P, and it is the same set in both copies (`Look`, and the arc is connected). Its length is read from the real field on U (`S11.U6_lengthReadout_comparison`, `P1853` for equal
sets in two charts, `P1863.same_size`). No new classes are needed. -/
def Gap3 : Prop := Settled (Given Jumps fun _ => Rims)

/-- ROOTS. If the closed cell of a root ([] or [0]) lies in P, the central loop lies in O; by `K13.SameLocal` it is the central loop of the other copy too, and the root point ρ is the same point. The
address b begins at the time 0 with the same source and the same cell, so it is the root on the same side: every other address has a cell strictly inside a root cell (`P1855Geo.nest_of`,
`P1862Descent`). Both source numbers are the relative length of the arc from ρ to the source on the same rim, in two charts of the same disk; the length is read from the real field near the loop, as in
Gap3 (`S11.U6_lengthReadout_comparison`, `P1853`). -/
def Gap4 : Prop := Settled (Given Jumps fun _ => Roots)

/-- **The plan for `K13.Gap8`.** -/
theorem Gap8_plan (h : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1552.Gap1) (g2 : CriticalFK.P1552.Gap2) (g3 : CriticalFK.P1552.Gap3)
    (g4 : CriticalFK.P1552.Gap4) (g5 : CriticalFK.P1552.Gap5) (g6 : CriticalFK.P1552.Gap6) (g7 : CriticalFK.P1552.Gap7) (g8 : CriticalFK.P1552.Gap8)
    (e1 : CriticalFK.P1553.Gap1) (e2 : CriticalFK.P1553.Gap2) (e3 : CriticalFK.P1553.Gap3) (e4 : CriticalFK.P1553.Gap4) : CriticalFK.K13.Gap8 :=
  assemble h g1 g2 g3 g4 g5 g6 g7 g8 e1 e2 e3 e4

end CriticalFK.P1553
#print axioms CriticalFK.P1553.Gap8_plan
