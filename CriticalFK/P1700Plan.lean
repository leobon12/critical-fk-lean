import CriticalFK.P1700Main
import CriticalFK.P1637Plan

/-! P1700, plan for `P1637.Gap3` (`CellsAgree`: two pairs of fans with one tree have the same cells up to a homeomorphism). TRUE, and proved here
from three independent pieces and `S48.FanMesh`. Proved: almost every fan is a `Picture` which follows the `Code` of its own paths and turns
(`P1700Fan`); the tree contains all paths and turns (`P1700Read`); two discs are glued to the sphere (`P1700Weld`); the assembly (`P1700Main`). -/
noncomputable section
namespace CriticalFK.P1700

/-- SOFT TOPOLOGY, no probability, no fans: two pictures (cells of all addresses in the closed disc) which follow one code differ by a homeomorphism.
Let R be the closure in disc x disc of the set of pairs (view a (o a u), view' a (o' a u)). R is compact and projects onto both discs (`dense`,
induction over the depth as in `P660.dense_cells`, then `mesh`). To show: (p,p'), (p,q') in R give p' = q'; the same with the sides exchanged; then R is
the graph of a homeomorphism (compact, Hausdorff). (1) view a (o a u) = view b (o b w) gives the same equation in the second picture: induction over
length a + length b; equal first letters: `inj`; different ones: `apart`, both points are on circles; a = []: `skeleton`, then `onto`, `glue`, `same`.
(2) Given eps let F be a finite set of addresses, closed under prefixes, which contains [] and all cells with diameter at least eps in one of the pictures.
R is contained in the pairs with address in F together with the products cell b x cell' b, b minimal outside of F: this union is closed, since
these products shrink to points and each contains a pair of F (a point of its circle, `glue`). (3) A pair of F and a product, or two different
products, which share p meet on circles, so by (1) their second points are within 2 eps. Cells: cell a is the closure of the skeleton points with
address a ++ b (`dense` in the cell a; the chart is injective on a compact set). Alternatively finite covers of mesh to 0. -/
def Gap1 : Prop := SoftPictures

/-- ONE STEP, deterministic: outer circle and jump circles of one step, label by label, as occurrences of the path; charts injective on the closed disc.
(a) Outer circle: `StepGeometry` gives the parent `parentComponent (disk, x)` and trunk 0 = root; `LabelInput` gives trunk 0 = parent.point a (sidePath a 0);
so the root is the label -l counted from the target x (l = left side at time 0, l + r = 1), and label t from the root = label t - l from x
(`P495.rerootDisk_label`); for contour coordinate at most 1 use `P183.point_le_one` and `P183.height_le_one`. (b) Jump circle: `PieceGeometry` clause 4 with
t = fract x or fract (-x) (labels depend on the fractional part: `P91.label_fract`), then `P489.exists_isJ` and `P489.aperture_point` (its `crd` is the
coordinate in `gateAt`; side, sign and time of the piece are read from the jump). `occ` is not the junk value: `P228.aperture_bounds`, `P183.one_lt_end`.
(c) Injective: on the ball by `CutDisk`; circle points are labels (`P1637.label_onto`), their images are points of the skeleton, which avoids the open piece;
on the circle by `JordanJump` (injective on [0, perimeter)). Files: P489Aper, P489Ball (`point_occ`), P183Labels, P484View (`piece_iff`), P1700Fan (`point_eq`). -/
def Gap2 : Prop := StepDrawn

/-- ORIENTATION: a homeomorphism k of the sphere which maps the closed unit disc to itself and carries the counterclockwise length labels of one regular
disk to those of another one is homotopic to the identity. Idea: labels are circleFrom x (F t) with F increasing and continuous on [0,1] from 0 to 1 (P91:
`label_cont`, `label_cdf`, `turn_label`), so on the unit circle k is w times exp(i b(w)) with b real and continuous on the circle. Let r be the map of the sphere
which turns every circle about 0 by b(z/|z|), fixing 0 and infinity: r is homotopic to the identity (scale b; `P481.homotopic_id` does it). k and r agree on the
circle, and both keep the closed disc and the closed outside. Two maps f, g to the round sphere S2 which are nowhere antipodal are homotopic by the normalized
chord (proof of `P262.homotopic_unitSphere`, there under a stronger hypothesis); antipodal values of k and r would both be on the equator, the unit circle, where
k = r. Transport to S2 by `onePointEquivSphereOfFinrankEq`, or do the two straight-line homotopies directly (in the disc, and in the outside after z -> 1/z). -/
def Gap3 : Prop := TurnDirect

/-- **The goal.** -/
theorem Gap3_plan (hM : S48.FanMesh) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P1637.Gap3 := cells_agree hM h1 h2 h3

end CriticalFK.P1700
#print axioms CriticalFK.P1700.Gap3_plan
