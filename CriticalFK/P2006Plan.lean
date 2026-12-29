import CriticalFK.P2006Assemble
import CriticalFK.P2006Inner
import CriticalFK.P1553Plan

/-! P2006: PLAN for `P1553.Gap2` (arrivals). The same gaps give `P1552.Gap4`: `Gap4_plan` below. Words: `P2006Defs`. Proved: the assembly (`P2006Assemble.relations`,
`arrivals`, `curves`), callers inside O₁ (`P2006Inner.inner`), equal target lists in smaller windows (`P2006Lists`). Open: one gap on one exploration and its tour (Gap1), four gaps which carry the
facts of P227 and P1896 over to our law (Gap2 to Gap5), and the finite classes themselves (Gap6), which is a statement about one fixed sample after Gap2 to Gap5. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2006
open CriticalFK.I01
open P1552 P1553

/-- FOUND. The callers which the tour visits are exactly the sides of loops and the ACTIVE returns (a sweep stops at the means c±2, there the cell is the inside of a loop). Work with
`P1862.Good` (`P1862.good_of`, all six gaps proved: `P1900.Gap1_of` … `P1905.Gap6_of`; go from `ForSurfaces` to `P1862.Typical` as in `P1868.joint_ae`). Every side of a loop is visited: `P1862.found`.
Every active return is visited: it is a component of the complement of the fan of its caller (`S10.L6_5_identification`), so go down as in `P1862.go_down`, `step`, `found` until a negative piece without targets
is cut off (`NoChain`); it is the region, by the nested sweep addresses (`P1896Slots`, `P214`). Conversely a visited caller is `Met` and kind 0 is active by definition; if a return were not active, its region
would be the side of a loop, so by `InLayer` and `CellsKept` the jump would be positive, but a return is entered at a negative jump (`Visit.Enters`). -/
def Gap1 : Prop := Typical fun w V => ∀ n, Visited V n ↔ Live w.2 n

/-- SLOTS. For almost every exploration all callers of kinds 0 and 2 have the almost sure facts of `P227.Slot` (chart, dense targets, fan, layer in the chart, reading of the field). Repeat `P227.slot_ae` and
`P227.slots_ae` (`P227SlotAe`, `P227Sampled`, `center_ae`, `layers_ae`) for one number n with `Met` in place of `Present`: they use of `ComparisonLaw` only the marginal of one caller, which is
`P1860.birth_slot`, and the fresh ends, which are `P1860.fresh_coupling`; valid charts are `Realizes.charts`, facts of the signed field come through `P1896.frames_ae` (without tidiness) or `P1853.field_ae`.
Callers of kind 1 have no valid charts here, so they are left out. -/
def Gap2 : Prop := Slots

/-- PAIRS. For almost every family of copies P6.13 holds for every two sampled paths, of two copies or of one, in every window X. `P226.P6_13_random_of` needs only the marginal law of each path, no independence:
`P227.pair_ae` with `P227.test_null`, as in `P227.tests_ae`. Take for Ω the whole space of (l, copies), because the null sets depend on l, then `Measure.ae_ae_of_ae_compProd` as in `P598.copies_typical`.
Prove it first for the countably many windows `P223.rwin`; for any X a portion with `HasRoom X` has a compact trace, so it lies in such a window inside X (`P223.exists_valid`), and `SameInside` passes to
smaller windows. Birth marginals only for callers with `Met` (`P1860.birth_slot`). -/
def Gap3 : Prop := Pairs

/-- FRAMES. V inside a connected window O inside U: every copy has finitely many callers which cross V and leave O (`P1896.large_finite`, `Typ.large`: such a caller has at least the diameter dist (V, Oᶜ)), and the
copies fall into finitely many classes in which every caller inside V is a caller of the other copy with the same node, kind and side. This is `P1896.partner` with the conclusion `Twin`, which its proof shows in the
case `hin`; the classes are those of `P1896.classes_at`. New against P1896: the common signed field is on O (by `K13.Knows` for windows inside O), not on U, and the explorations need not be tidy: tidiness is used
there only for lengths (`rim_eq`), which do not occur here. -/
def Gap4 : Prop := Frames

/-- BASES. For every finite cover A of a compact part of a connected window O by small balls the copies fall into finitely many classes, and the copies of one class, in any order, are together a base of P227
(`P227.Base`: lifts, one signed field on O, fine callers, finitely many pictures). It is the first half of the proof of `P1896.agree` with a sequence of copies in place of a pair: `P1896.Fit` (`fit_ae`),
`P1896.Data` (`exists_data`), `exists_scale`; the finite set of pictures depends only on the common field on O (`Data.same`, `Data.pat`). The field and the central loop come from `K13.Knows` with
O inside a larger connected window (`P2006.exists_room`). -/
def Gap5 : Prop := Bases

/-- CROSSINGS. V inside a connected window O inside U: finitely many classes in which a caller which is not inside O has a partner with the same picture in V, the same order of every route in V and, for routes which
end in V, the same end and the same ordered list of targets in V. Fix one sample with Gap2 to Gap5 and one class of Gap5 for a chain of windows (`P227.exists_wins`, K the closure of V, `P227.exists_balls`). Repeat
`P227Big` (`exists_markers`, `cls₀`, `cls`, `cls_finite`, `cls_pair`) for callers with `Met`: put the source point and the list `localTarget` into the class in place of `Cpl.near`; they are finitely many by `Few` and
the fourth clause of `P598.SameLocal`. Divide the copies by the set of classes which the callers with `Live` realize. Two callers of one class have equal readouts to one common target (`same_local`) and the same set
of readouts to outer targets (`same_exterior`), and a readout shows the order of the visited points (`P227.covered`). A route which meets V has its rim or its layer in V, so the caller crosses. -/
def Gap6 : Prop := Slots → Pairs → Frames → Bases → InRoom fun O O₁ => Classes fun w w' => Crossing O O₁ w.2 w'.2

/-- Callers inside O₁ have the same routes in the copies of one class. -/
theorem inner_classes (hF : I01.FieldInputMeasurable) (h2 : Slots) (h3 : Pairs) (h4 : Frames) :
    InRoom fun O₁ _ => Classes fun w w' => Inner O₁ w.2 w'.2 := by
  intro V O hVO hO Ω _ x T F L hb q hq U hU κ hκ hK
  obtain ⟨p1,p2,p3,-⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  have a1 := onCopies_typical (κ := κ) (U := U) (h2 Ω _ x T F L hb q hq)
  have a2 := h3 Ω _ x T F L hb q hq U hU κ hκ hK
  have a3 := h4 V O hVO hO Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  filter_upwards [a1,a2,a3,@hK i5] with l l1 l2 l3 l4
  filter_upwards [l1,l2,l3,l4] with ω b1 b2 b3 b4 hOU
  obtain ⟨M,c,hc⟩ := ((b3 hOU).2).and (show Classes (fun w w' : Full => K13.SameLocal V O w.2 w'.2) ω from b4 V O hVO hOU hO)
  exact ⟨M,c,fun s t e => inner hVO (b1 s) (b1 t) (b2 s t) (hc s t e).1 (hc s t e).2.1⟩

/-- **The plan for `P1553.Gap2`.** -/
theorem Gap2_plan (hF : CriticalFK.I01.FieldInputMeasurable) (h1 : CriticalFK.P2006.Gap1) (h2 : CriticalFK.P2006.Gap2) (h3 : CriticalFK.P2006.Gap3) (h4 : CriticalFK.P2006.Gap4)
    (h5 : CriticalFK.P2006.Gap5) (h6 : CriticalFK.P2006.Gap6) : CriticalFK.P1553.Gap2 :=
  relations hF h1 (h6 h2 h3 h4 h5) (inner_classes hF h2 h3 h4) fun _ _ _ _ _ _ _ _ hP hO f f' hc hi g g' e _ _ => arrivals hO f f' hc hi g g' e hP

/-- **The same gaps give `P1552.Gap4`**. -/
theorem Gap4_plan (hF : CriticalFK.I01.FieldInputMeasurable) (h1 : CriticalFK.P2006.Gap1) (h2 : CriticalFK.P2006.Gap2) (h3 : CriticalFK.P2006.Gap3) (h4 : CriticalFK.P2006.Gap4)
    (h5 : CriticalFK.P2006.Gap5) (h6 : CriticalFK.P2006.Gap6) : CriticalFK.P1552.Gap4 :=
  relations hF h1 (h6 h2 h3 h4 h5) (inner_classes hF h2 h3 h4) fun _ _ _ _ _ _ _ _ hP hO f f' hc hi _ _ _ => curves hO f f' hc hi hP

end CriticalFK.P2006
#print axioms CriticalFK.P2006.Gap2_plan
#print axioms CriticalFK.P2006.Gap4_plan
