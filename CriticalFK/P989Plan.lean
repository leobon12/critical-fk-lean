import CriticalFK.P989Topology

/-! P989: the topological obstruction is proved; two independent facts about
the occupied S44 cutting tree remain. No further loop or probability lemma
is needed. The assembly does not need the `Cells` premise of P609.Gap6. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P989

/-- **A terminal disk meeting a bead is below an immediate piece** (`Refinement`,
`P989Outline`). Use `P468.bead_append_ancestor`, `cell_bead_subset`,
`bead_same_level_unique`, `cell_child_disjoint` in `P468Addresses` to compare
the reversed addresses. Equal addresses give the old-side piece; a proper
descendant gives the first child; a proper ancestor is disjoint. Different
root sides are disjoint by `P468.cutList_entry` and `S41.GoodCut` uniqueness,
using a completion with bank chosen separately on each side. Use
`bead_charted` to pass between spherical domains and regions. -/
def Gap1 : Prop := Refinement

/-- **Occupied immediate pieces have good charts and are pairwise disjoint**
(`Pieces`, `P989Outline`). For chart goodness use `P609.next_in` and
`P609.cell_of` with `charted`; at the root switch sides with `P609.lists_zero`.
For disjointness adapt `P468.cutList_completion` and `cutList_domain_unique`
(`P468Disjoint`) to a bank depending on the side (needed at level zero).
Then `Sk15.comp_eq_of_mem` separates the raw domains, `P609.piece_facts`
identifies their chart images, and the bead's `Gd.inj` preserves disjointness. -/
def Gap2 : Prop := Pieces

theorem Gap6_of_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P609.Gap6 :=
  Gap6_plan overlap_of h1 h2

end CriticalFK.P989

#print axioms CriticalFK.P989.Gap6_of_plan
