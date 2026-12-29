import CriticalFK.P1824Glue
import CriticalFK.P1824Area
import CriticalFK.P1473

/-! P1824: `P1621.Gap6`, places of the flags which a block does not cover. The limit of the uncovered flags is what the late positive
nodes in the sweeps and terminals outside of the block leave (`limit_eq`, with the covering statement `P1473.late_covers`); which nodes
these are is read from tree and marks (`out_read`); the cell of a node is the closed side of a loop with the area of the node
(`nodeHasSide`), so it is read from the marked sphere, the height and the tree. -/
namespace CriticalFK.P1824

/-- **`P1621.Gap6`**, from the existence of the tree and the fan theorem of Section 4.8, two statements of Section 2 and
Proposition 5.9 of Section 8. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (hC' : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1621.Gap6 :=
  outside_of h1 h3 hC hC' h9 (P1473.late_covers h1 h3) (P1822.nodeIsSide_of hC' h9 (nodeHasSide h1 h3 hC h9))

end CriticalFK.P1824
#print axioms CriticalFK.P1824.Gap6_of
