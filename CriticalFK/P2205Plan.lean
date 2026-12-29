import CriticalFK.P2205Twin
import CriticalFK.P2025Plan

/-! P2205, plan for `P2025.Gap7` (branches of single labels convert). The four missing pieces are statements on ONE surface and one chart; everything about twins is proved (`P2205Twin.short_of`). Also used: gaps 5 and 6 of the plan P2025. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2205
open I01 P701 P1622 P1624 P1998 P2025

/-- Consumer a passage or a terminal (`LeadRule`): a label of p which q sees alone, without an arc, is the active slot at the begin of q. It has the number 0 in both lists of q (`sideLabels`), so its shift is minus or plus its position; and the arc of p which it bounds or lies on is seen by the other list, down to the number 0.
Cases: p the passage just before q (p sees its active slot at 0, each side of q continues one side of p); a jump between p and q: after a bridge the active slot is the neighbour of the paired slot, inside p, one list goes on along p and the other one leaves it; after a ring it is a slot at an end of the ring, or inside it (then both lists have long arcs, no single label).
Exception: an untouched fresh terminal has one list, its rim from slot 0, and the inner side of its ring (red side of the central ring) runs against it, number (N - n) mod N: the position 0 has the number 0 and is alone; the list 1 is empty, so `Reach` fails (`Covers` gives an element). Arcs with a bounded number of labels do not occur elsewhere:
the ends of arcs are readings, constant or of the order of the scale (`P1645.SeenTame true`, `P1647.tame_of`). Use: `P1647Main.use_all_sweep`, `use_all_terminal`, `P1648Main.consumers`, `P1648Places.slot_rel`, `P1648Read.central_read`, `P1804Wrap`; for the same lists: `P2180Read`, `P2180Source`, `P2180All`, `P2181Runs`, `P2181Eat`, `P2181Vals`; one stable sample: `P1772.late_run` as in `P2205Kinds.kinds_ae`. -/
def Gap1 : Prop := OnSurfaces LeadRule

/-- Consumer a bridge or a slice of a ring (`JumpRule`). Its lists are read from `MosaicPiece.inputs`: a bridge has the active slot in both lists and the paired slot in the list of its side only, all with the number 0; the slice which holds the root of its ring has the active slot in both lists, with the number 0; other slices and the central ring have empty lists (then A = C = False).
So a row is one label of p with the number 0, its value is minus or plus its position, different rows are different positions, and an arc is impossible, because an arc needs many numbers of q or, by `Arc`, one number for many positions. A = `the active slot is a label of p, for all large sizes`: the active slot before a jump is new (`P1648.tops_fixed`, `P1647.TopsFixed_of`), so p is the passage just before and the position is 0.
C = `q is a bridge and its paired slot is a label of p`, σ = the side of the bridge, B = limit of its position over the scale; B > 0: the detached disk is macroscopic, or p begins at a positive distance (`P1645.SeenTame true`). A and C do not depend on the size on a stable sample. No places are used.
Use: `P1647Jump.use_all_jump`, `bridge_eats`, `face_eats`, `holds_fixed`, `P2181Eat.eat_jump`, `eat_all_jump`, `P2181Vals`, `P1772.late_run`. -/
def Gap2 : Prop := OnSurfaces JumpRule

/-- The paired slot (`PairedSpot`). If the last position is ω > 0, q is a bridge and the label is its paired slot (a slice of a ring only sees the active slot, whose position is 0). (1) p is a passage or a ring (`P2205Kinds.kinds_ae`). (2) ω lies strictly inside the interval of positions of p: the level at which a jump lands is not the last level of a side of another passage and not a cut of a ring
(distinct values of the path: `P1644.Fine`, `P1645.SeenTame true`; all smaller positions are taken: `P1647Slots.side_new`). (3) The cell of a bridge is its active edge (`MosaicPiece.cell`, `activeEdgeTrace`), and active and paired slot are the two sides of one edge of the map (`IsPeelEvent`, last clause for bridges): the two traces have a common point, and the edges are small, so in the limit the piece is
the place of the label. It is not empty because the sphere is compact. (4) The label has its position in every window around ω, so its place is in `rim`. Use: `P2025Defs.trace`, `P1626`, `P1647Jump.bridge_eats`, mesh: `S48.FanTheorem`, `P1469.whole_ae`. -/
def Gap3 : Prop := OnSurfaces PairedSpot

/-- A created interface is a simple curve (`SimpleRims`): two disjoint closed windows strictly inside the interval of positions have disjoint places, and the place of a window is not empty (compact sphere; a window contains slots by `Covers`). Slice of a ring, outer or inner side: the ring is a simple loop and the slots follow it (`P2252`, `P2249.Gap2_of`, `P2248.Gap1_of`, `P2218.Gap2_of`: slots with close places have close numbers).
Passage: its new side u is made of outer sides of rings which are still there at its end; a double point of ONE side would be a contact between two levels of the same side, and the exact contacts (`S07.P5_3`) join two levels only if one of them has left the rim, or if they stand on different sides, or at the active slot, which has the number 0 and is not strictly inside.
Only one side at a time is claimed, and only inner windows. Use: `S07.P5_3`, `S08.P5_11`, `S48.FanTheorem`, `P2137.arc_set`, `P2252`, `P1469.extraction_of`. -/
def Gap4 : Prop := OnSurfaces SimpleRims

/-- **`P2025.Gap7` from the four pieces**, with gaps 5 and 6 of the plan P2025. -/
theorem Gap7_plan (g1 : CriticalFK.P2205.Gap1) (g2 : CriticalFK.P2205.Gap2) (g3 : CriticalFK.P2205.Gap3) (g4 : CriticalFK.P2205.Gap4) (g5 : CriticalFK.P2025.Gap5) (g6 : CriticalFK.P2025.Gap6)
    (s1 : CriticalFK.S48.TreeExists) (s2 : CriticalFK.S48.FanTheorem) : CriticalFK.P2025.Gap7 := by
  have K : OnSurfaces fun x L c b s => P1629.Normal c → Known x L c b s := by
    intro κ Ω _ x T F L hb c hc hR
    filter_upwards [basics_ae s1 s2 κ Ω x T F L hb c hc hR, kinds_ae s1 s2 κ Ω x T F L hb c hc hR, g5 κ Ω x T F L hb c hc hR, g6 κ Ω x T F L hb c hc hR,
      g1 κ Ω x T F L hb c hc hR, g2 κ Ω x T F L hb c hc hR, g3 κ Ω x T F L hb c hc hR, g4 κ Ω x T F L hb c hc hR] with s a1 a2 a3 a4 a5 a6 a7 a8 b hN
    exact ⟨a1 b, a2 b, a3 b, a4 b hN, a5 b, a6 b, a7 b, a8 b⟩
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K' U ha hK hU A _ μ q hμ hq h1 h2 hf
  filter_upwards [along K hx hq.fst h1, along K hy hq.snd h2] with i a1 a2 e e' hp hn hT hS hC r1 r2 r3
  obtain ⟨⟨hc, hR, hN⟩, ⟨hc', hR', hN'⟩, hl, hg, hg', -, -, hW⟩ := id hp
  -- also right if `TwinPieces` gets a third property of the codes
  have hR1 : e.1.HasReservoir := by first | exact hR | exact hR.1
  have hR1' : e'.1.HasReservoir := by first | exact hR' | exact hR'.1
  exact short_of ht ha hl hc.2.2.1.1.2 hc'.2.2.1.1.2 hW (a1 e.1 hc hR1 hg.1 e.2 hN) (a2 e'.1 hc' hR1' hg'.1 e'.2 hN') r1 r2 r3

end CriticalFK.P2205
#print axioms CriticalFK.P2205.Gap7_plan
