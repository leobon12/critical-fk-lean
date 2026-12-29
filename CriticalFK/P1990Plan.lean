import CriticalFK.P1990Moves
import CriticalFK.P1998Plan
import CriticalFK.P1998Special

/-! P1990: PLAN for `P1998.Gap4` (shared ends, with similarity and balls), and so for `P1622.Gap1`. The words are in `P1990Rel`: `Stand` = (fields of the input, base of the exploration), `standLaw`,
`marks` = (J, J', number of the central wall), `Mates` = `P1998.Partner` read from the bases, `lengthOn e k` = length on the rim of caller k as a measure on the sphere, `TwinRim`, `OverPairs`.
Proved here: given fields and base all ends are fresh (`stand_fresh`); the coupling of the bases from Gap1 and Gap2 (`bases_of`); laws of the readings from Gaps 3 to 5 (`row_ac`, `fresh_ac`); one
coupling with equal readings, and what it reaches (`coupling_over`, `reaches_lift`). So no gap speaks of sources, targets, root point or conditional laws. The gaps do not use each other. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace CriticalFK.P1990

/-- SIGNS DO NOT SEE THE REAL FIELD (one surface of any kind). Up to null sets the real field in the chart `marks`, with its height, is independent of (J, J', number of the central wall). Idea: marked
sphere and height have the class of `K13.classOf` (`K13.surface_class`): state and CLE4 are independent, central loop by counting measure, height independent (free) or 0 (unit), colour bit false. In the
chart `marks` the loops are the old ones moved by a Moebius map which reads state and marks only, so by Moebius invariance (`S02.CLE4SphereLaw`, `P1758.MapInputs`) they are independent of the resampled
state. The colour reads whether the interior of the central loop, that is the side without the old ∞, contains the first mark; given state and loops both answers have positive probability, because the old
∞ is itself an area sample (`ST2.ResamplingInvariant`, `P1433Swap.pcrit_swap`; absolute continuity from exchanging one sample: `P1180Glue.exchange_null`). J and J' given these: `K13.IsExploration.field` and
`fieldInputLaw` (`P1990.painted_every`, `P1853Seen.field_seen`); they read loops and colour only (`FieldCompanionKernelSpec`: J is independent of the state). The number of the central wall is a function of
J' and the central loop. Finish with `P1990Apart.apart_left`, `apart_right`. -/
def Gap1 : Prop := SignsApart

/-- ONE CLASS OF SIGNS, KEPT BY SIMILARITIES. The law of (J, J', number of the central wall), moved by w ↦ z + a w, has no new null sets for any other surface y. (i) One class for all surfaces of
both kinds: as in Gap1 it is built from CLE4 in the chart, a loop by counting measure, a colour of which both values have positive probability, and the painted kernel for J and J'. Prove it by yourself or
by `K13OneLaw`; only `≪` is needed. (ii) ζ m: J and J' pulled back (`P701.zoomFields`, `P705Readouts.zoomFields_measurable`; `P1914Place.zoom_back`), and as number the wall of the moved J' which has
the moved trace, the least one: a Borel choice, as the traces are determined by countably many tests. (iii) Such a wall exists and the moved triple has the same class: walls move with the field
(`P1915Walls.pull_walls`, `system_transport`), CLE4 is invariant under similarities, counting measure is kept (S01.P2_6), interior is kept as ∞ is fixed. The number must be that of a wall with parity
false; its trace occurs once (`P1896Slots.address_inj` uses the same fact). In the case z = 0, a = 1 take ζ = id up to `localField ⊤`. -/
def Gap2 : Prop := SignsMove

/-- LENGTHS ON THE RIMS OF MATES. For almost every coupled pair of bases, for the two blue roots and for all mates k, k': `TwinRim`, and rims of callers inside O lie in U. Idea: J' and the central wall
agree through the similarity, so mates have the same domain (`Partner`, `P1897Callers` for the change of callers; for the roots colour, trace and mean), and the charts `quantum` differ by a disk automorphism
(`P231.exists_relative`). `pos`, `pos'`, `atoms`, `arcs`: the disk is good (`P1860Nice.disks_ae`, `P223GoodDisk`): the length charges every arc of the circle and no point, and only countably many points
of the circle go to one point of the sphere. `near`: on a window W off the balls the field of y is the moved field of x plus a smooth f; so the length is that of x times a positive continuous density
(`P223LengthEq.length_local` for the local dependence, `P619Edge.crit_weyl`, `P619Len.circleLen_add` for the density: the critical length of ANY field under a change continuous up to a flat edge or the circle; `P99Critical.critical_shift` for constants; `MoT.S03A2.EdgeWeyl` is for γ < 2 only). `same`: f = - log t on U, density 1/t;
the factor |a| of the similarity is in `zoomFields` already. Statements for uncountably many W follow from countably many balls. Inside O: rim ⊆ closure of the region (`S11.InternalCaller`; O is bounded, so the
region does not contain ∞). A caller of kind 1 never occurs (`Met`). -/
def Gap3 : Prop := TwinRims

/-- MEASURABILITY. "k' is the mate of k" and "caller k is met and lies in O" are null measurable for every coupling Θ of two bases (only `Couples` matters). Idea: `K13.Met`, kind, mean and domain of a caller are read
from J' and the number of the central wall through chosen lifts and an infimum (`depth`), so Borel sets are not at hand; but on a set of full measure they are given by countable tests: a caller is present and has
domain D exactly if .. (`P1896Slots.slot_of`, `P1896Lists`, `P214`, `P1945Read.shows_measurable`, `P1945Event`), and the region is the open set `embed '' D`, read by rational points (`P1945Read.shows_measurable`).
`Names` is a countable Boolean combination of presence, kind and equality of regions; equality of a region with the moved region of the other base is a countable intersection over rational points.
Inside O: `closure ⊆ O` with compact closure of O is a countable union over an exhaustion of O (`P223.measurable_closure_sub`, `P1247.measurable_closure_sub`). Go from one base to the pair by `Couples.left`, `Couples.right` (`P1622Assembly`:
`Couples.fst_ae`, `snd_ae`) and `NullMeasurableSet.preimage`. Another way: all these sets are analytic. -/
def Gap4 : Prop := MatesMeasurable

/-- FEW CALLERS CROSS (one surface of any kind). Only finitely many callers which do not lie in O have positive length of their rim in V. Idea: the rim lives on the circle (`P1860Nice.disks_ae`), its image lies in the
closure of the region, and V is open; so the domain meets V. As its closure is not contained in O, its diameter is at least the distance of the compact closure of V from the complement of O, which is
positive (if O is the whole plane, there is no such caller). Then `P1896Slots.large_finite`. Its hypotheses hold for almost every J' (`P1853Seen.field_ae`, `field_nice`,
`P1896Field`), and the central wall is a wall of parity false (`Rooted`: `K13.IsExploration.shown`, as in `P1896Copies.Typ.rooted`). From the exploration to `standLaw`: as in the proof of `P1990.stand_fresh`,
or `P1992.lower`. -/
def Gap5 : Prop := FewCross

/-- **`P1998.Gap4` from the five pieces** and two named steps. -/
theorem Gap4_plan (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) : P1998.Gap4 := shared_moves hC h6 g1 g2 g3 g4 g5

/-- The old goal, the special case z = 0, a = 1 without balls. -/
theorem old_Gap1_plan (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) : P1622.Gap1 := P1998.gap1_of (shared_moves hC h6 g1 g2 g3 g4 g5)

end CriticalFK.P1990
#print axioms CriticalFK.P1990.Gap4_plan
#print axioms CriticalFK.P1990.old_Gap1_plan
