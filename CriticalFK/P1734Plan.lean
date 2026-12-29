import CriticalFK.P1734Final
import CriticalFK.P1682Plan

/-! P1734: the two pieces which are left of `P1682.Gap2` beside the pieces 1 to 5 of `P1158`. All other steps are proved in `P1734*.lean`.
Notation (`P1734Defs.lean`): `lastDisk g`, `lastSlot g` the disk and the active slot where the route of `g` stops; `SameProf x x' D D' j`: D and D' have at
the slot j a bridge with first pieces of the same length, or both a ring of degree 1 whose loops have the same coin; `Lifts`: callers and routes outside. -/
noncomputable section
namespace CriticalFK.P1734

/-- One route in two maps with the same outside, when D is the disk in which a route at or below the caller STOPS (`StopBelow`); `P1158.Gap4` treats only a disk
which is apart or cut off. Before the stop the steps are transported as there: induct on the fuel (P659 `events_related`, `traces_related`), D lies in the child
or in the survivor, `FAttach.unique`. New is the end: let E be the last disk of the route in x, E' the same with D' in place of D. Halting depends only
on the profile at the active slot and on one coin (P1734End `prof_of_halt`, P952 `halt_dir`, P656 `complete_bridge_left`, `complete_face`, P480 `fatt_left`,
`not_both`). If E = D, `SameProf` gives the same profile and coin, the lengths of the frames agree, so no step in x'. If D is smaller, a later route took
away the active edge of E, so the bridge or the ring lies outside of D and `Outside`, `Tape.loops` transport it. Several routes may stop in the same disk D
(new targets, same active slot): the profile serves all of them. Fuel: `P70.tutteSide_card`. -/
def Gap1 : Prop := StopRoute

/-- Both fans outside of the survivor at l, from the two statements on routes. As `P1158.Gap5`, along the address: the callers above l are at or above the parent g
of l, and D is `lastDisk g` (P1734End `survivor`), so `StopBelow` holds for them; every other caller not below l is disjoint from D (P1158Tree `callers_apart`),
there `TraceLift` applies. Children: `detachedCaller` and `terminalCaller` correspond (sources and rims from `Tape.births`, eligible lists by filtering with related
names), the sort is stable and reads perimeters only (`DiskLift.per`), so equal places correspond (models: P659Children, P659Descend). At l itself the
caller of x' has the disk D' (same boundary darts, no other triangle by the volumes in `DiskLift.cases`), and it is again the survivor, not a detached disk,
since these are disjoint (P913 `children_apart`). Direction: `Tape.loops`. -/
def Gap2 : Prop := CriticalFK.P1158.TraceLift → StopRoute → StopFan

end CriticalFK.P1734

/-- The bound with readings on both sides. -/
theorem CriticalFK.P1734.Gap2_plan (h1 : CriticalFK.P1734.Gap1) (h2 : CriticalFK.P1734.Gap2) (g1 : CriticalFK.P1158.Gap1) (g2 : CriticalFK.P1158.Gap2)
    (g3 : CriticalFK.P1158.Gap3) (g4 : CriticalFK.P1158.Gap4) (g5 : CriticalFK.P1158.Gap5) : CriticalFK.P1682.Gap2 :=
  CriticalFK.P1734.twoSides_of g1 g2 g3 g4 g5 (h2 g4 h1)
