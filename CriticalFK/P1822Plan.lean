import CriticalFK.P1822Glue
import CriticalFK.P1822Side
import CriticalFK.P1822Late2
import CriticalFK.P1822Cell

/-! P1822: PLAN for `P1621.Gap4` (places of the callers below the entries of a block, in the chart `marks`).
Proved: the reduction to (A) `LateRead`, (B) `CellFromNodes`, (C) `NodeIsSide`; (A) `lateRead` and (B) `cellFromNodes`, with the lemmas of P1471;
(C) from `NodeHasSide`. Open: `Gap4` alone, the side of a positive node (P1852). The former Gap1 to Gap3 are gone. -/
noncomputable section
namespace CriticalFK.P1822

/-- A positive node is a side of a loop. The finite cell of e lies in a ring of one loop (`P1587Ring.caller_ringed`; the disk is not empty by
`P1483.Full`, the bit is false by `P1335.bit_ae`). Along every ultrafilter the loop converges to a loop of the sphere or shrinks (`P1587Outside.loop_limits`). It does not
shrink: the area of the node and that of its outside are positive (`P1160.Good.area_pos`). The upper limit of the cells is then the closure
of one side (`Ringed.connected`, `P1587Barrier.finite_barrier`, `near_limit`, `mark_side`), and the areas converge to the measure of this
side, since the trace has measure 0 (`P191.trace_open_plane`, `P589.surface_core`); units: exp (2 height). Two ultrafilters give the same
side by its area (`sides_apart`), so the whole sequence has this limit. `P1621.kind_of_surface` reduces to the two kinds. -/
def Gap4 : Prop := NodeHasSide

/-- **`P1621.Gap4` from the one open piece.** -/
theorem Gap4_plan (k1 : S48.TreeExists) (k2 : S48.FanTheorem) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h4 : Gap4) : CriticalFK.P1621.Gap4 :=
  pairCells_of hC h9 (lateRead k1 k2) (cellFromNodes k1 k2) (nodeIsSide_of hC h9 h4)

end CriticalFK.P1822
#print axioms CriticalFK.P1822.Gap4_plan
