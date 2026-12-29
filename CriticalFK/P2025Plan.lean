import CriticalFK.P2025Rows
import CriticalFK.P1998Plan

/-! PLAN of P2025 for `P1998.Gap3` (the other rows of twin blocks). Proved: the rows `.left`, `.right`, `.terminal` (`P2025Limit`, `P2025Term`, `P2025Easy`); for `.transport`, `.threshold`: limits and form of the rows, "equal labels
stand at equal places" (`arc_overlap`), and the matching of the branches in their order (`branch_twin`, `rows_of`). Open: seven statements, none uses another one. Gaps 1 to 4 (places) and 7 speak of twins, gaps 5 and 6 of one surface and one chart.
Words: `P2025Defs`. All windows of positions lie strictly inside an interval, so single labels at the ends of an interface never matter in gaps 1 to 5. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 P701 P1622 P1624 P1998

/-- Rims of the entries of twin blocks: the slot at the length α from slot 0 of entry ι of x, and at α/t in y, have corresponding places. The trees are already converted (`TwinTrees`), the names agree, and all cells of callers below the entry agree (`TwinPieces`, codes `.inl (i,a)`).
Idea: the tree fixes the route of a caller, so for almost every α the negative child whose arc of rim contains the slot, and by recursion a sequence of nested cells; their diameters tend to 0, so the place is their common point; the other α by continuity of the rim (`P2137.arc_set`, `labels_dense`,
`rim_continuous`). Slot 0 is the source for a stopped or continued caller; for a fresh one it lies seed times perimeter before the source (the seed is in `nodeNames`), and the source is the limit of the children cut off at times tending to 0. Compare `P2082.path_match` (whole rims, fields used) and `P2024Defs` (`Walk`: curve of a caller read in the tree).
Ranks of entries settle: `P1693.rank_ev`, `P1772Ranks`; passage from one surface to pairs: `P1624.along`. Named steps: S07.P5_3, S08.P5_11, S48.FanTheorem, S48.BoundaryNear, I01.ChartsFromInput. -/
def Gap1 : Prop := OnMoved EntryRims

/-- Interfaces of passages of twin blocks, if the rims of the entries convert. Created slots (outputs): on each side the positions from 0 to length minus least length; consumed slots (inputs): from 0 to starting length minus least length (`P1647.newLabels_eq`, `P1647Slots.side_old`, `side_new`).
Both are read from the side path of the passage, which converts (`TwinSweeps`), so the intervals of positions convert. Place of a created slot at the height u of its side: it was made at the last time at which the side was at most u, that is on the outer side of a positive child, whose rim is the rim of an entry (`EntryRims`), thin ring
between them (`SliceBalance`, `P872.ring_set`); a consumed slot lies on the rim of the negative child which swallowed it. Which entry, and at which time: jumps of the converted path are distinct in size, so entry i belongs to the same jump in x and y (`P1772.sweep_route`, `P1693.rank_ev`). Remaining α: density and closed windows (`trace`).
Named steps: S07.P5_3, S08.P5_11, S48.BoundaryNear. -/
def Gap2 : Prop := OnMoved fun x y L N t z a e e' q => EntryRims x y L N t z a e e' q → SweepRims x y L N t z a e e' q

/-- Interfaces created by rings, slices of rings and slices of the central ring, outer and inner side (`RingPanel.interface`: bases counted from the begin of the slice). The length of the outer side converts by `TwinChunks`, the inner side has the same limit length (`SliceBalance`, `P1819.chunk_limit`).
Places: the part of the piece between the fractions s and t of its outer length is the code `.inr (k,s,t)` of a refined piece, so it agrees by `TwinPieces`, for all rational s < t; the slots between s and t of the length, on either side, tend to the same arc as this part, because the ring is thin. Finished: `P2137.arc_set`, `ring_set`, `part_set`, `part_ae` (limits of slices
for any sequence of sets which follow the labels), `P1345Rings`. No field and no tree is needed. The outer list is filtered by the slots which are still there after the step: at most a bounded number at the ends is missing (`P1648Read.face_read`, `central_read`). -/
def Gap3 : Prop := OnMoved RingRims

/-- Interfaces consumed by terminals, if the rims of the entries convert. Terminal number i of the block is entry number ι, its position in `compiledLayout.terminals` (`blockEntry_terminal`, `terminals_twin` in `P2025Term`, `P2025Easy`). An untouched fresh disk has one interface, its boundary from slot 0: this is `entryFace`. In every other case slot 0 is the active slot, and the two interfaces are the
sides of the frame, counted from the active slot: position n on the left is slot n of the rim, position n on the right is slot (perimeter minus n) (`frameAt`, `P1648Places.slot_rel`); the lengths of the sides over the scale are the first point of the path at the root of the tree (`node_perimeter` in `P2025Limit`, `P1557.path_zero`), which converts by `TwinTrees`. The two cases are told apart by the mode of the
entry (`TwinNames`). So this is arithmetic of positions, reflected windows as in `P2025Arc.shift_forth`, `shift_back`. -/
def Gap4 : Prop := OnMoved fun x y L N t z a e e' q => EntryRims x y L N t z a e e' q → TerminalRims x y L N t z a e e' q

/-- One surface, one chart: if two interfaces p (created) and q (consumed) of the block have at least one common label, and along an interval of positions stand at the same places, then they have the same LABELS there, with one shift. The premise "a common label" is needed: outer and inner side of a thin ring stand at the same places and have no common label.
Idea: a label is a slot on one side of one ring, or of the central loop; since p and q share a label, q works inside of the disk to whose rim p belongs, so all slots of q on the arc look to the side of p. A created slot belongs to one ring (`P1984Names`, `P1689Slot`); two different loops, or two sides of one disk, never have an interval of the rim in common (double points of a rim contain no interval:
`S07.ExactContacts`, `JumpGeometry`), and place is a one-to-one function of the position on small intervals; so the slots of q near a place are those of p near it. Slots of p which are on the rim of q form one interval of positions (`P1647Arcs`, `P1648.outer_seen`, `inner_seen`, `P1981`), hence one shift w; w over the scale tends to v by the places. If q is a jump, it has positions 0 only and the premise fails.
Named steps: S07.P5_3, S08.P5_11, S04.L4_5, S48.FanTheorem. -/
def Gap5 : Prop := OnSurfaces PlacesGiveLabels

/-- One surface, one chart: shape of the branches between two interfaces; no places, only lists and limits of lengths. By `P1648Main.consumers`, `P1647Main.use_all_sweep`, `use_all_terminal`, `P1647Jump.use_all_jump` the labels of p which q sees form finitely many arcs, whose ends are readings in `P1645.Seen true`; by `P1645.SeenTame true` (`P1647.tame_of` with `P1681.Gap8_of`)
each reading is constant from some size on or of the order of the scale, so an arc is long or has a bounded number of labels. (1) the last position is such a reading. (2) `transportValues` keeps the LAST occurrence of a value (`List.dedup`), and source lists are sorted, so branches are ordered by last positions; if two have one limit, the difference is bounded and the earlier one is the long arc.
(3) what p has on the rim of q is one interval of a circle, cut at the active slot and at the target of q, so an arc is one branch up to its end; jumps consume single slots, only passages and rings create any; the number k of a branch does not depend on the size (`P1648.transports_of`: orientation and signature settle). (4) two long arcs of one pair differ by a turn around the rim, so their shifts differ by a
perimeter over the scale. Only the orientation of the row occurs (the other one has as many values as labels). One stable sample: `P1772.late_run`, as in `basics_ae` (`P2025Rows`). -/
def Gap6 : Prop := OnSurfaces fun x L c b s => P1629.Normal c → BranchShape x L c b s

/-- Branches which do not end with an arc (single labels) convert, if all interfaces convert. By the shape of the lists the label is the first slot of p or of q (the active slot), the slot paired by a bridge, or a slot next to the root of a fresh disk; its position in the other interface is 0, a perimeter, or an end of a long arc.
Idea: `SameLocal` contains the wiring (`Wiring.ends`: which interface contains the first and the last label of which; `Wiring.link`: older, joined, born, side of a ring) and the numbers of all branches, so the case is the same in x and in y (`K16Wiring.table_one`, `wiring_of_sample`). Then: if a neighbour of the label belongs to a long branch, also of the interface on the other side of the same piece, use that this branch converts
(`arc_overlap`, `overlap_convert`, `long_partner` in `P2025Branch` give it from gaps 5 and 6; or directly by labels). If q is a bridge, its place is its cell, the active edge (`TwinPieces`, whole piece), and the positions of p at this place are at most two, 0 and the paired one: both occur or `Wiring.ends` says which one. A passage which begins or ends at a neutral mark has its end at a place of the rim which is passed once. The active
slot before a jump or at a neutral mark is new (`P1648.tops_fixed`), so p is then the passage just before and the position is 0. Named steps: S07.P5_3, S48.FanTheorem. -/
def Gap7 : Prop := OnMoved fun x y L N t z a e e' q => SweepRims x y L N t z a e e' q → RingRims x y L N t z a e e' q → TerminalRims x y L N t z a e e' q → ShortBranches x y L N t z a e e' q

/-- **`P1998.Gap3` from the seven pieces.** -/
theorem Gap3_plan (g1 : CriticalFK.P2025.Gap1) (g2 : CriticalFK.P2025.Gap2) (g3 : CriticalFK.P2025.Gap3) (g4 : CriticalFK.P2025.Gap4) (g5 : CriticalFK.P2025.Gap5) (g6 : CriticalFK.P2025.Gap6)
    (g7 : CriticalFK.P2025.Gap7) (s1 : CriticalFK.S48.TreeExists) (s2 : CriticalFK.S48.FanTheorem) : CriticalFK.P1998.Gap3 := by
  have b1 := easy_ae s1 s2
  have b2 := basics_ae s1 s2
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A _ μ q hμ hq h1 h2 hf
  filter_upwards [g1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf, g2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf, g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    g7 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq h1 h2 hf,
    along b1 hx hq.fst h1, along b1 hy hq.snd h2, along b2 hx hq.fst h1, along b2 hy hq.snd h2, along g5 hx hq.fst h1, along g5 hy hq.snd h2, along g6 hx hq.fst h1, along g6 hy hq.snd h2]
    with i e1 e2 e3 e4 e7 a1 a1' a2 a2' a3 a3' a4 a4' e e' hp hn hT hS hC n r r' hr hr' ho
  obtain ⟨⟨hc, hR, hN⟩, ⟨hc', hR', hN'⟩, hl, hg, hg', -⟩ := id hp
  have r0 := e1 e e' hp hn hT hS hC
  have r1 := e2 e e' hp hn hT hS hC r0
  have r2 := e3 e e' hp hn hT hS hC
  have r3 := e4 e e' hp hn hT hS hC r0
  have r4 := e7 e e' hp hn hT hS hC r1 r2 r3
  exact rows_of ht ha hl (a1 e.1 hc hR hg.1 e.2) (a1' e'.1 hc' hR' hg'.1 e'.2) (a2 e.1 hc hR hg.1 e.2) (a2' e'.1 hc' hR' hg'.1 e'.2) (a3 e.1 hc hR hg.1 e.2) (a3' e'.1 hc' hR' hg'.1 e'.2)
    (a4 e.1 hc hR hg.1 e.2 hN) (a4' e'.1 hc' hR' hg'.1 e'.2 hN') r1 r2 r3 r4 hT hS hr hr' ho

end CriticalFK.P2025
#print axioms CriticalFK.P2025.Gap3_plan
