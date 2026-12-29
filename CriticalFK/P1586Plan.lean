import CriticalFK.P1586Glue
import CriticalFK.P1586Compose

/-! PLAN for `P1432.Gap1` (inputs over two copies of the fields which agree on U share an isolated disk). Proved here: the
readings and their measurability (`P1586Content`), the coupling (`P1586Glue`), the composition of the two parts
(`P1586Compose`). Open: three statements about ONE surface. None has a second copy of the fields or a coupling. -/
noncomputable section
namespace CriticalFK.P1586

/-- `InteriorContents` (`P1586Defs.lean`): tree and places below an isolated disk, with the labels of its first node counted
from its SOURCE (`turned`), can be drawn from both fields on U alone, up to null sets, and with positive mass if a wall
surrounds K in U. Idea: take a wall W of J in U around K, a Borel choice from the local fields (`S10.P6_1_local`: the walls in U are
a function of J on U; `P545Walls`). Given both fields the central loop lies outside the disk of W with positive chance (its
weights are positive functions of the lengths), then the disk is the cell of a noncentral positive fresh caller. Given fields and central
loop, the directions of the loops are fair coins and all sources and targets are independent, by boundary length; the tree
in the disk is the exploration read from these and from h on the disk. So its law is a function of the fields on U.
Use `P598.Gap4` (the tree is an exploration, `Realizes`; P1549), after passing to a surface with blocks and the same
input law (only `inputLaw x` matters here), `S11.callerEndpointLaw`, `P598.treeBelow`. Do NOT
claim equality of laws address by address: the number of the disk among its siblings depends on its direction; only
domination of the sum over all addresses is asked. Test: K empty; nested walls; the central loop inside the disk (not counted). -/
def Gap1 : Prop := InteriorContents

/-- `LocalTouch` (`P1586Defs.lean`): the point where the route of the parent touched the rim of the disk. Source and labels of the
fresh caller are fractions counted from this point (`I01.callerNode`; `faceBase` starts at the active edge), so two inputs can only
share the disk if it is the same point; the comment of `P1432.Gap1` does not mention this. Given both fields and the turned content,
the content has a law which dominates a nonzero law read from the fields on U and the turned content. Idea: only the touching
point is missing (order and labels follow from it almost surely). Look at central loops inside U, close to the
rim, outside the disk: each has positive chance given the fields. With positive chance the route from there finds the disk before it
leaves U, and then the touching point is read from the signed field on U and from source and targets in U. That such a loop exists
almost surely: the field outside the disk near its rim is a free field with constant boundary value; look at disjoint small half
disks along the rim, the event has a chance bounded below in each (scaling) and they are nearly independent. The turned content is
independent of the route of the parent given fields and directions. Files: P598Slice (`branchOf`, `Realizes`), S11, S07, S10;
steps S10.P6_1_local, S09.P5_16. No coupling, no content of the disk. -/
def Gap2 : Prop := LocalTouch

/-- `ColourOf` (`K14Colour.lean`) for every free surface: the colour of an isolated disk is a Borel function of the fields in U and the place of the disk. Idea: the places code the closed disk D ⊆ U of the caller; its boundary is a
wall of J, and the signed wall sample J has, on the side D, the mean 0 modulo 4 in height-gap units if this side is blue, 2 modulo 4 if it is red (p. 142,
`I01.wallBlue`; `P705.paintedKernel` for the law of J given the marked sphere). The mean on D is a Borel function of J on U and the place of D (`P545.Carrier`,
`P545Walls`, `S10.P6_1_local`). It remains: `P598.blueAt` (parity of the positive callers above a in the tree) is the colour of this side; for the finite
maps `P595.mosaic_blue`, in the limit `PrimaryCellComparison` and the comparison of the loops, or, with the clause of K13, `Visit.Shows` and the clause `field`
(`K13.ColourRead`, the same statement with this clause: prove that one). No copies, no coupling. -/
def Gap3 : Prop := ColourRead

/-- **`P1432.Gap1`** from the three pieces and the measurability of the input with its fields. -/
theorem Gap1_plan (h1 : CriticalFK.P1586.Gap1) (h2 : CriticalFK.P1586.Gap2) (h3 : CriticalFK.P1586.Gap3)
    (hF : CriticalFK.I01.FieldInputMeasurable) : CriticalFK.P1432.Gap1 :=
  gap1_of_contents hF (contents_of_parts hF h1 h2) h3

end CriticalFK.P1586

#print axioms CriticalFK.P1586.Gap1_plan
