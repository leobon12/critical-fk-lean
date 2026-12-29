import CriticalFK.P609Main
import CriticalFK.P609Fresh

/-! P609, plan: what is missing for `S49.E2_loops`. Proved: the tree and its first line (`P609Tree`, `P609Rgn`), the part of the tree below a node
with its field is a new tree with its field (`P609Step`, `P609Fresh`: `node_ker`, `fresh_k`, `fresh`), the Borel function `L` of nested loops with
its law in every marked chart (`P609Nst`), the exactly covariant reader (`P609Read`), and the assembly (`P609Node`, `P609Main`: `loops_of`).
The definitions of the facts stand in `P609Core`. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P609

/-- **The layer at the nodes of value 0** (`TreeLayer`): the final cells of the tree are the cells of the two-valued set `S44.loopLayer` of its field, at the root and in every disk of value 0.
Idea: for a kind `k` with zero boundary values `rgn_k` and `Ker` give by `P460.coupling_of` (chart `P460.hdsk`) a `TwoValuedCoupling` of `dWin`; uniqueness in `S43.U6_1a` identifies it
with `loopLayer`; the cells are read as in `P460.cell_node`, `P460.node_cell` (`P460Cells`; model of the whole proof: `P460.exists_mate`, `P460.Mate`). At the node `ν` use `fresh`
(null sets pull back). -/
def Gap1 : Prop := S43.U6_1a → TreeLayer

/-- **The surfaces of S44 are the nodes of the tree** (`SameNodes`), up to dilations of the charts. Idea: induction over the level. The line of a node is `lin` of its field
(`first_line` with `fresh`; `lin_node`). The dilation from the chart of the node to the canonical chart of S44 is a Borel function of the length field and of `cut ν`, hence independent of the field in the node, and the line commutes almost surely with it (`P469.ae_line_random_dil`, `P467.mv_law`).
A piece of the list `S44.cutList` (exists by `P467.tree_ok`; `P468.cutList_entry`) and a child of the splitting `std` have the same domain and the same ends (`P460Kids`, `P289.chord_geometry`),
so the two charts differ by a dilation. -/
def Gap2 : Prop := S41.C2 → SameNodes

/-- **Nested loops under a random chart** (`RandomChart`). Idea: for one fixed chart `F` this is `P38.conformal_readout` with `P38.s43_ae_node_conformalCompatible` (`F` extends to a homeomorphism of the sphere,
as in `P626.inner_chart_extension`; or avoid the extension and use `P460.coupling_of`, which allows every conformal bijection), with `P38.s43_nestingReader_heightShift` for the constant `c`. For a random `F` one needs that the set of
the pairs (ω, k) with equal layers at all nodes is measurable: as in `P38ConformalLocal` (`measurable_conformalCompatible`, `P202.measurable_firstLayer`), but jointly in the chart: open sets are compared
on rational closed balls, `F(ball) ⊆ open set` is measurable because the values of `F` at rational points are. Then Fubini. -/
def Gap3 : Prop := S43.U6_1a → RandomChart

/-- **The loops in the disks of the tree** (`TreeCells`). Idea: let `ν` be a disk with the value `c`. By `TreeLayer` at the root and at `ν`: if `c = ±2λ` the region of `ν` is a cell of the layer
of the whole field with the label `c`; if `c = 0` the cells of the layer in this region are the cells of the layer of the restricted field. Then all vertices of the nested tree (`P38.nodeState`) in this region
are the vertices of the nested tree of the restricted field (deterministic induction: `P38.nestingSubtreeReader_singleton`, `P38.nestingLoopReader_append`), and `RandomChart` with `fresh` (chart `Tr0.ch ν`, field minus `c`)
carries them to `L` of the field in the chart. For `c = ±2λ` the boundary of the region is one more loop: `S49.withEdge`. No other loop is in the closed region, since two Jordan domains in the half-plane with the same
boundary are equal. -/
def Gap4 : Prop := S43.U6_1a → TreeLayer → RandomChart → TreeCells

/-- **From the tree to the surfaces of S44** (`Charts`, `Cells`, `Cover`). Idea: an almost sure statement on `D2 ⊗ (tree ⊗ field)` is one on `duoLaw` (`P25.ae_map_of_ae`; the field has the law `zeroLaw` by `mean_k`).
`Charts`: `P25.Tr.Ok.gd` and `gd_dil` through `SameNodes`. `Cells`: `TreeCells` in the chart of the node, then the dilation `a` of `SameChart`, a Borel function of the length field and `cut ν`, so `L_dil` holds for it almost surely (`fresh`, `big_meas`). `Cover`: a loop of `L` lies in the closure of a cell of the first layer, this is a final node (`TreeLayer`),
and above it there is a node with `IsDisk`, which is a disk of S44 (`SameNodes`, last clause). -/
def Gap5 : Prop := S43.U6_1a → S41.C2 → TreeLayer → TreeCells → SameNodes → Charts ∧ Cells ∧ Cover

/-- **Every loop is in exactly one piece** (`Place`). Idea: by `Cover` the loop is in the closure of a disk; this disk is below the bead (otherwise the two regions are disjoint), so it is in one piece of the bead. Uniqueness: a simple loop inside `ℍ` which is contained
in the closures of two disjoint Jordan domains of `ℍ` (`Charts`) would be the boundary of both. The pieces of one node are disjoint components (`P468.cutList_entry`, `S41` lists, clause 2 of `CutData.Of`). The loop is in `ℍ` by `L_in`. -/
def Gap6 : Prop := S43.U6_1a → S41.C2 → Charts → Cover → Cells → Place

/-- **The loops in a bead are a Borel function of the bead** (`Beads`). Idea: the disks below a bead are given by the same recursion as `S44.bead`, `S44.cell`, started in the surface of the bead at its level (Borel by `P467.row`: `P467Row`, `P467Tree`).
`B` collects the loops of `Lc` in these disks, carried by the charts: a countable family of loops, `P38.selectedLoopCollection` with `P38.measurable_selectedLoopCollection`; the image of a loop under a chart is read by
`P38.compactJordanReader` from a compact set which depends measurably on chart and loop (`P38CompactMeas`, `P38BoundaryMeas`). Where the family is not a locally finite family of simple loops put the empty collection (`P38CollectionEvents`; change on a null set as in `bad`, `P609Nst`).
By `Place` and `Cover` a loop of `L` in the bead is in exactly one of these disks, and `Cells` reads it there. -/
def Gap7 : Prop := S43.U6_1a → S41.C2 → Charts → Cover → Cells → Place → Beads

theorem E2_loops_plan (h : S43.U6_1a) (c2 : S41.C2) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) :
    CriticalFK.S49.E2_loops := by
  have t := g1 h
  have n := g2 c2
  obtain ⟨hC, hD, hV⟩ := g5 h c2 t (g4 h t (g3 h)) n
  have hP := g6 h c2 hC hV hD
  exact loops_of h c2 hC hD hP (g7 h c2 hC hV hD hP)

end CriticalFK.P609
