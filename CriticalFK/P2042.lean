import CriticalFK.P2042Read
import CriticalFK.P2042Firm
import CriticalFK.P2042Moved
import CriticalFK.P1552Plan

/-! P2042: **readouts of two explorations** (`P1552.Gap7`, `P1993.Gap6`), both from the pair lemma `P2042.readouts`. For copies all facts hold almost surely for each copy, and one class is enough. For the moved
exploration w of `P1993.Twins` the facts come from r (`soft_moved`), those of r' hold almost surely. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552
open P1991 (Able)

/-- The named earlier statements which both goals use. -/
structure Named : Prop where
  cuts : Inputs
  nodes : S44.R_jumpNodes
  sphere : S02.CLE4SphereLaw
  walls : S10.P6_1

theorem Named.input (H : Named) : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.sphere H.walls.1)

/-- One exploration with all its branches. -/
structure Whole (r : Full) : Prop where
  able : Able (r.1.1,r.2)
  firm : ∀ n j, K13.Met r.2.1 n → Firm (K13.branchOf r.2.1 n j)

theorem Whole.callers {r : Full} (h : Whole r) {V : Visits} (hV : Tour r V) : ∀ n, Visited V n → ∀ j, Caller r.2 n j ∧ Firm (K13.branchOf r.2.1 n j) := by
  rintro n ⟨b, rfl⟩ j
  have hn : K13.Met r.2.1 (V b).caller := P1991.tour_met hV.1 b
  exact ⟨⟨h.able.known.shown.charts _ hn, _, _, rfl, h.able.node hn j⟩, h.firm _ j hn⟩

/-- **Almost every exploration, for surfaces of every kind.** -/
theorem whole_ae (H : Named) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel K13.Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, Whole r := by
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  have h := P1992.lower H.input hx hq ((P1991.able_ae H.nodes H.sphere H.walls H.cuts.cut ox hq).and (firm_ae H.cuts hq))
  exact h.mono fun r h => ⟨h.1, h.2⟩

/-- Copies have one real field on U. -/
theorem onCopies_local {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel K13.Input Data} {U : Window} {κ : Kernel Full Seeds} :
    OnCopies x q U κ fun ω => ∀ s t, P599.localData .marks U (ω s).1 = P599.localData .marks U (ω t).1 := by
  intro i a
  have iS : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  have k := P598.copies_typical (K13.jointInput x q ⊗ₘ κ) (localPool_measurable U) (p := fun l w => P599.localData .marks U w.1 = l.1)
    (ae_of_all _ fun r => rfl) (measurableSet_eq_fun ((P599.localData_measurable .marks U).comp measurable_snd.fst) measurable_fst.fst)
  exact k.mono fun l hl => hl.mono fun ω hω s t => (hω s).trans (hω t).symm

theorem real_of {r r' : Full} (h : Whole r) (h' : Whole r') {U : Window} (e : P599.localData .marks U r.1 = P599.localData .marks U r'.1) :
    restrictField U r.2.1.1.2.1 = restrictField U r'.2.1.1.2.1 := by
  have e1 : r.2.1.1.2.1 = (inputFields .marks r.1).1 := h.able.known.shown.real
  have e2 : r'.2.1.1.2.1 = (inputFields .marks r'.1).1 := h'.able.known.shown.real
  rw [e1, e2]
  exact congrArg Prod.fst e

/-- **`P1552.Gap7`**, one class. -/
theorem Gap7_named (H : Named) : P1552.Gap7 := by
  intro Ω _ x T F L hb q hq U _ κ hκ _ W P O hW hPW hPO _ _
  obtain ⟨p1, p2, p3, -⟩ := H.input .free Ω x hb.1 .marks (by decide)
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  have k1 := onCopies_typical (κ := κ) (U := U) (whole_ae H hb.1 hq)
  have k2 := onCopies_local (x := x) (q := q) (U := U) (κ := κ)
  intro i a
  filter_upwards [k1, k2] with l l1 l2
  filter_upwards [l1, l2] with ω h1 h2
  refine ⟨1, fun _ => 0, fun s t _ V V' hV hV' g g' J => ?_⟩
  exact readouts (subset_closure.trans hW.2) hPW (subset_closure.trans hPO.2) (fun n hn j => ⟨((h1 s).callers hV n hn j).1, ((h1 s).callers hV n hn j).2.toSoft⟩) ((h1 t).callers hV')
    g.level g'.level (real_of (h1 s) (h1 t) (h2 s t)) J

/-- **`P1993.Gap6`.** -/
theorem Gap6_named (H : Named) (hs : S43.U6_1a_signs) (m2 : S44.Q13_fresh) : P1993.Gap6 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ _ _ q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ _ _
  have hF := H.input
  have := K13.surface_finite hx.1
  have ox := K13.surface_onSphere hx.1
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  have hC := P474.critMap_exists_of H.cuts.cut.h53'
  have WI : P1761.WallInputs := ⟨P201.U6_1a_new, hs, H.sphere, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, H.walls⟩
  have hw := P1992.lower hF hx.1 hq (P1853.field_ae H.sphere H.walls (P1915.pull_walls WI ⟨P463.Q13_chart_of P201.U6_1a_new, m2, P463.Q13_transport_of, hC, P460.Q13_trunk_of, q2, H.cuts.cut.dense⟩ z ha) ox hq)
  have hS := P1992.lower hF hx.1 hq (P1991.sweeps_ae H.sphere H.walls ox hq z ha)
  refine ⟨_, _, (whole_ae H hx.1 hq).and (hS.and hw), (whole_ae H hy.1 hq').and (P2056.second_ae H.sphere H.walls hs H.cuts.cut.h53' H.cuts.cut.dense m2 hF hy.1 hq' z ha),
    fun r hr r' hr' w M A A' g _ g' _ al J => ?_⟩
  obtain ⟨r1, r2, r3⟩ := hr
  obtain ⟨r1', r2'⟩ := hr'
  have o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2) := ⟨al.signed.symm, al.root.symm⟩
  refine readouts (U := U) ((subset_closure.trans hWV.2).trans (subset_closure.trans hVU.2)) hPW (subset_closure.trans hPQ.2) (fun n hn j => ?_) (r1'.callers g'.tour) g.level g'.level al.real.symm J
  obtain ⟨b, rfl⟩ := hn
  exact soft_moved ha r1.able r2 r3 r1.firm r2' o M (P1991.tour_met g.tour.1 b) j

/-- **Readouts for classes of copies.** -/
theorem Gap7_of (hJ : CriticalFK.S44.R_jumpNodes) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (meas : CriticalFK.S44.CriticalReadout_measurable) (law : CriticalFK.S44.Q17_law) :
    CriticalFK.P1552.Gap7 := Gap7_named ⟨⟨⟨h53, h53', h57, mixed, dense, clock⟩, meas, law⟩, hJ, hC, h6⟩

/-- **Readouts for an exploration and its moved image.** -/
theorem Gap6_of (hJ : CriticalFK.S44.R_jumpNodes) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (meas : CriticalFK.S44.CriticalReadout_measurable) (law : CriticalFK.S44.Q17_law)
    (hs : CriticalFK.S43.U6_1a_signs) (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P1993.Gap6 := Gap6_named ⟨⟨⟨h53, h53', h57, mixed, dense, clock⟩, meas, law⟩, hJ, hC, h6⟩ hs m2

end CriticalFK.P2042
#print axioms CriticalFK.P2042.readouts
#print axioms CriticalFK.P2042.Gap7_of
#print axioms CriticalFK.P2042.Gap6_of
