import CriticalFK.P988Scale
import CriticalFK.P988Outline

/-! P988: the remaining independent parts of P609.Gap5.
The field marginal, transfer to duoLaw, and Charts are proved in P988Law/P988Charts.
P988Scale supplies a positive Borel scale invariant under erasing the subtree. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P988
open P609

/-- Random dilation covariance in an occupied disk. Fix the length field and node;
use `fresh` (P609Fresh), `disk_val` and `centered_marginal` (P988Scale/P988Law).
The scale depends only on `cut ν` by `nodeScale_cut`. Fubini applies to the Borel
equality event using `L_meas`, `big_meas` (P609Nst/P609Read), `P467.measurable_dp`,
and `measurable_nodeScale`. Use `L_dil` on each constant-scale section, pull back
the fresh product, then apply Fubini in the length field. -/
def Gap1 : Prop := S43.U6_1a → NodeDil

/-- Transport TreeCells to the canonical cells, assuming the random covariance
statement `NodeDil`. `P467.tree_ok P467.c1_holds`, `P609.cell_G0`, `cell_one`,
`P468.cell_charted`, `ChartMatch.quantum`, `P467.dl_G0` and `md_dl` identify the
SameChart dilation with `nodeScale`. `P468.cell_auxCharted`/`ChartMatch.aux` identify
the auxiliary field. Compose LoopsBy using `big_loops`, `P611.withEdge_dil`,
`P612.loopsBy_congr`, `sameChart_image`; conclude by `to_duo`. -/
def Gap2 : Prop := S41.C2 → NodeDil → TreeCells → SameNodes → Cells

/-- Cover every loop by a canonical disk. Use `nst_read`, `L_raw`, `loop_of_map`
(P609Nst) and `P38.s43_readout_iff`/`node_domain_subset_parent` to put each loop in
the closure of a first-layer cell. TreeLayer at [] identifies that cell with a
final node. Induction on the address gives an IsDisk ancestor of every final node
(`P609.bd_leaf`, `Kn.nxt`); `P25.Tr.Ok.V_mono` gives region containment. The last
clause of SameNodes and `sameChart_image` identify its S44 cell; use `to_duo`. -/
def Gap3 : Prop := S43.U6_1a → TreeLayer → SameNodes → Cover

theorem Gap5_of_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) : P609.Gap5 := by
  intro h c2 ht hc hn
  exact ⟨charts hn, g2 c2 (g1 h) hc hn, g3 h ht hn⟩

end CriticalFK.P988

#print axioms CriticalFK.P988.Gap5_of_plan
