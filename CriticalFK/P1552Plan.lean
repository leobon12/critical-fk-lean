import CriticalFK.P1552Core
import CriticalFK.P1552Glue

/-! P1552: PLAN for `K13.Gap7` (passages). **`K13.Gap7` is false until ONE sign in `P598.SamePassage` is corrected**. `Gap7'` is `K13.Gap7`
with the corrected sign (`P1552Trans`), and `Gap7'_plan` proves it from the eight gaps. After the correction the same term proves `K13.Gap7`.

The words are in `P1552Defs`: `Tour w V` (V are the visits which the tree of w shows), `track`, `side`, `jump`, `piece`, `life` of the branch (n,j), `Covers` (the address which follows a
branch at a time), `Look`, `SamePast`, `Mates`, `Meet`. `Good w V` (`P1552Pass`) = Tour, Births, Coverings, Level. A gap about one exploration is `Typical P`; a gap about copies is
`Settled R` (finitely many classes; W any window inside U; P in W and inside a CONNECTED O inside U). The gaps 4 to 8 may assume `Good` for both copies, and what stands in `Given`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01

/-- BIRTHS. The readings of `P598Tree` (`BornAt`, `trunk`, signs, sources) in words of the branch of the visit, for almost every exploration. `P1860.nice_ae` makes all branches of the
callers good (`NiceFan`: lifetime, one side jumps at a time, simple trunk). `born`, `all`: the children are numbered by size, all sizes are different, and the perimeter of child i is the size of
jump i (`P1860.jump_split`, `cut_time`, `kids_range`, `kids_anti`; `K13.cut_unique`). `source`: a fresh source is not the touching point, a caller which is not fresh starts after time 0. `sign`:
`K13.side_rule` for positive children, `Child` for negative ones. `trunk`: the closed cell of a child contains the trunk at its time (`NiceRun.root`), small jumps are dense
(`P472.jumps_dense`), small cells have small diameter; the cell is `P1552.core_of`. The clause `core` of `Births` is proved (`Marks.births`). -/
def Gap1 : Prop := Typical Marks

/-- COVERINGS. Every time u of a branch (n,j) of a visited caller belongs to exactly one address of the tour. Existence: begin with the fresh address of n (goal 0) and go down; whenever the goal
is cut off from j at a time ≤ u, take the child of this jump. Its goal is the least target which stays there, so it is at most j and larger than the goal before: at most j+1 steps.
Before the separation the two branches agree (`Agree`; target invariance of `S07.P5_7a`, `S44.R_jumpNodes`; `P1946.step_visit` does one such step for the constructed surface, `P1862.step` for the
regions). Uniqueness: two addresses of one caller either follow each other or were separated before they began; a caller is entered only once (`Later` begins after `start`; `P1862Descent`,
`P1855Geo.nest_of`). -/
def Gap2 : Prop := Typical Coverings

/-- LEVEL. The trunk of the branch (n,j) on the sphere is continuous and injective before its end (`P1860.nice_ae`: `NiceRun.trunk`; the chart is injective on the closed disk, `Realizes.charts`),
and it is the level line `S11.fanPortion` of the same caller, with the same order. The second part: both are read from one scalar field in one disk (`S11.fullBranch`, `S11.fanPortion`); the trunk is the
line for `S44.trunkAt` (`P466.run_trunk`, `P466.trunk_trace`, `P476.curve_eq_trunk`, `S10.P5_7_line`); go to all callers by `P1862.transfer` with `P1862.fresh_ctx`. The end of the line is excluded as
a point, because a representative of a curve may rest there. -/
def Gap3 : Prop := Typical Level

/-- CURVES. Finitely many classes; in one class every route which reaches a point z of P has a partner which looks the same in O and has the same points of O before z, in the same order. Take
O ⊂ O₁ ⊂ O₂ inside U (`H24.hold`) and `K13.Knows` for (O₁,O₂): one signed field on O₂, the same sources, and the same callers inside. A caller which crosses O has finitely many patterns, and the
function z ↦ past of z is one of finitely many (S11.P6_14, P6_14_refinement, U6_targetIntervals: the finite list is for the whole function, not for each z; proofs in P227). Divide the classes once
more by the set of the (pattern, function) which visited callers realize. The statements of S11 speak of `ComparisonLaw`; pass to our law through `S11.U6_localVersions_atoms`. If the
central loop lies in O, first cut out a ball inside it. -/
def Gap4 : Prop := Settled (Given (fun _ _ _ _ _ _ _ => True) fun _ => Curves)

/-- JUMPS. Finitely many classes; in one class, where two mates meet at a point x of P, they jump alike: same side, same sign, and the pieces have the same trace in W. Mates have the same past
in O and go on in the same way after x, so near x one sees whether the trunk touches the rim (negative jump) or a loop (positive jump), and on which side the route goes on. A piece which stays in O is
bounded by the past, the rim or a loop in O, so it is the same. Pieces which leave O are large, so each copy has finitely many at points of P, and mates have them at the same points; their traces in
W, also in other components of U, are from a finite list (S11.P6_11, S10.L6_5_crosscuts, `S07.JumpGeometry`). -/
def Gap5 : Prop := Settled (Given (fun _ _ _ _ _ _ _ => True) Jumps)

/-- BREAKS. Finitely many classes; in one class, where two mates meet at x, an address begins in one copy exactly if one begins in the other, with the same bits. At x the disk splits into A (cut off)
and B. The address goes on into the part with the LEAST target number, and a new one begins in the other part. The numbers of exterior targets are not known, and their place among the local ones is
not bounded over the copies; still finitely many points x are open: if B leaves O, its rim begins at x and leaves P, so it contains one of finitely many arcs of the rim in O, hence a target with a
local number at most N, the same N for all x. So only parts A with a local target below N are open, and these have finitely many x. `K13.Knows` gives the order of the local targets (`localTarget`).
The bits: fresh addresses of n show kind and side (`Look`), the red root the coin of the blue one, all later addresses (false,false): finitely many alternatives. -/
def Gap6 : Prop := Settled (Given Jumps fun _ => Breaks)

/-- READOUTS. An arc in P takes the same time in both copies, and a side on which no piece leaves W changes by the same length. Time is read from the number of small jumps on the arc
(`S07.IntrinsicClock`, `S11.U6_clockReadout_callers`), and small pieces are the same by `Jumps`. The change of a side is the limit of compensated sums of its jumps; each jump is the length of a piece
or loop inside W, read from the real field on U, which is the same (`S11.U6_lengthReadout_comparison`, `P1853` for lengths of equal sets in two charts, `P1863.same_size`). No new classes are
needed: this holds for any two good copies with the same fields on U and with `Jumps`. -/
def Gap7 : Prop := Settled (Given Jumps Readouts)

/-- CHILDREN. A child which two mates lose where they meet, and which stays in W, has the same entry mode, the same tree and the same cells in both (`P598.SameChild`, in normal form: targets are
numbered again inside the entry, so exterior numbers drop out). By `Jumps` the two pieces are equal. The piece is connected, so it lies in one component of U; there `K13.Knows` gives the same
sources and target lists for all callers inside. A fresh child: `P1855.inside_same` (everything below is the same), or `S11.C6_15_future`; it is touched at the same point. A child which is not
fresh keeps the list of its caller: the targets on the piece are local and have the same order, and its goal is the least of them. NOT needed: `S11.U6_birthAttachments`. -/
def Gap8 : Prop := Settled (Given (fun W P O w V w' V' => Jumps W P O w V w' V' ∧ Breaks P O w V w' V') Children)

/-- **`K13.Gap7` with the corrected sign, from the gaps.** -/
theorem Gap7'_plan (h : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1552.Gap1) (g2 : CriticalFK.P1552.Gap2) (g3 : CriticalFK.P1552.Gap3)
    (g4 : CriticalFK.P1552.Gap4) (g5 : CriticalFK.P1552.Gap5) (g6 : CriticalFK.P1552.Gap6) (g7 : CriticalFK.P1552.Gap7) (g8 : CriticalFK.P1552.Gap8) :
    CriticalFK.P1552.Gap7' :=
  assemble h (fun Ω m x T F L hb q hq => (g1 Ω m x T F L hb q hq).mono fun _ k V hV => (k V hV).births hV) g2 g3 g4 g5 g6 g7 g8

/-- **The plan for `K13.Gap7`** (the sign in `P598.SamePassage` is corrected, so the two texts are the same). -/
theorem Gap7_plan (h : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1552.Gap1) (g2 : CriticalFK.P1552.Gap2) (g3 : CriticalFK.P1552.Gap3)
    (g4 : CriticalFK.P1552.Gap4) (g5 : CriticalFK.P1552.Gap5) (g6 : CriticalFK.P1552.Gap6) (g7 : CriticalFK.P1552.Gap7) (g8 : CriticalFK.P1552.Gap8) :
    CriticalFK.K13.Gap7 := CriticalFK.P1552.Gap7'_plan h g1 g2 g3 g4 g5 g6 g7 g8

end CriticalFK.P1552
#print axioms CriticalFK.P1552.Gap7'_plan
