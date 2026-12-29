import CriticalFK.P1048Atlas
import CriticalFK.P1048Borel
import CriticalFK.P892Plan
import CriticalFK.P991
import CriticalFK.P993
import CriticalFK.P781Length

/-! P1048: completion measurability of the failure of the welded atlas. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P1048
open P721 S49 ST3 P626 P891

theorem measurable_regular : MeasurableSet {k : PField | RegularLength k} := by
  have hp : Measurable (perim 2 : PField → ℝ≥0∞) :=
    (Measure.measurable_coe MeasurableSet.univ).comp P601.measurable_circleLen
  have h1 : MeasurableSet {k : PField | BoundaryGood k} :=
    (measurable_cg (P625.flat_slab zero_lt_one)).preimage (measurable_chg 2 (P625.conf_angle 0))
  have h2 : MeasurableSet {k : PField | 0 < perim 2 k} := measurableSet_lt measurable_const hp
  have h3 : MeasurableSet {k : PField | perim 2 k < ⊤} := measurableSet_lt hp measurable_const
  have h4 : MeasurableSet {k : PField |
      S04.CircleLength (S04.finiteVersion (circleLen 2 k)) (perim 2 k).toReal} :=
    P781.measurableSet_circleLength2.preimage
      ((P91.measurable_finiteVersion.comp P601.measurable_circleLen).prodMk hp.ennreal_toReal)
  convert h1.inter (h2.inter (h3.inter h4)) using 1
  ext k
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hf => ?_
  have : IsFiniteMeasure (circleLen 2 k) := ⟨hf⟩
  have he : (S04.finiteVersion (circleLen 2 k) : Measure ℂ) = circleLen 2 k :=
    P91.finiteVersion_coe _
  change _ ↔ S04.CircleLength (S04.finiteVersion (circleLen 2 k) : Measure ℂ) _
  rw [he]

theorem measurable_chartField : Measurable fun q : PField × chartGood =>
    chg 2 pWin (chart q.2.val) q.1 :=
  S05M6.measurable_chg_family 2 (F := fun f : chartGood => chart f.val)
    (fun f => chart_conf f.property) fun _ _ => (chart_eval _).comp measurable_subtype_coe

theorem measurable_match : MeasurableSet {q : (PField × Loop) × chartGood | imageMatch q.1.2 q.2.val ∧
    RegularLength (chg 2 pWin (chart q.2.val) q.1.1)} := by
  have m1 : Measurable fun q : (PField × Loop) × chartGood => (q.1.2, q.2.val) := by fun_prop
  have m2 : Measurable fun q : (PField × Loop) × chartGood => (q.1.1, q.2) := by fun_prop
  convert ((P992.Gap2_of chartGood P991.Gap1_of subset_rfl).preimage m1).inter
    ((measurable_regular.preimage measurable_chartField).preimage m2) using 1
  ext q
  exact and_congr_left' (and_iff_right q.2.property).symm

abbrev Q : Type := (PField × Loop) × (chartGood × (ℕ → halfGood × halfGood))

theorem measurable_atlas :
    MeasurableSet {q : (PField × Loop) × (chartGood × (ℕ → halfGood × halfGood)) |
      imageMatch q.1.2 q.2.1.val ∧ RegularLength (chg 2 pWin (chart q.2.1.val) q.1.1) ∧
      (∀ n, Weld q.1.1 q.1.2 (q.2.2 n).1 (q.2.2 n).2) ∧
      circleLen 2 (chg 2 pWin (chart q.2.1.val) q.1.1)
        {z | ∀ n, chart q.2.1.val z ∉ arc (q.2.2 n).1} = 0} := by
  have m1 : Measurable fun q : Q => (q.1, q.2.1) := by fun_prop
  have m2 : Measurable fun q : Q => (q.1.1, q.2.1) := by fun_prop
  have m3 (n : ℕ) : Measurable fun q : Q => (q.1, q.2.2 n) := by fun_prop
  have hμ : Measurable fun q : Q => circleLen 2 (chg 2 pWin (chart q.2.1.val) q.1.1) :=
    P601.measurable_circleLen.comp (measurable_chartField.comp m2)
  have mΩ : MeasurableSet chartDomain := by
    rw [chartDomain, P615.ring_union_circle zero_lt_one]
    exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have mc : Measurable fun p : Q × ℂ => chart p.1.2.1.val p.2 :=
    (measurable_ext_joint (Ω := chartDomain) mΩ).comp
      (show Measurable fun p : Q × ℂ => (p.1.2.1.val, p.2) by fun_prop)
  have hS : MeasurableSet {p : Q × ℂ | ∀ n, chart p.1.2.1.val p.2 ∉ arc (p.1.2.2 n).1} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    have m4 : Measurable fun p : Q × ℂ => (p.1.2.2 n).1.val := by fun_prop
    exact (measurable_arc.preimage (m4.prodMk mc)).compl
  have h1 := measurable_match.preimage m1
  have h2 := MeasurableSet.iInter fun n => measurable_weld.preimage (m3 n)
  have h3 := measurable_section hμ hS (measurableSet_singleton 0)
  convert h1.inter (h2.inter h3) using 1
  ext q
  simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, mem_singleton_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hr => and_congr_right fun _ => ?_
  rw [ite_eq_left (show circleLen 2 (chg 2 pWin (chart q.2.1.val) q.1.1) univ < ⊤ from hr.2.2.1)]

/-- The coded atlas predicate is measurable for the completion of every s-finite law. -/
theorem coded_null (ν : Measure (PField × Loop)) [SFinite ν] :
    NullMeasurableSet {q : PField × Loop | ¬ CodedRegular q.1 q.2 ∨ CodedAtlas q.1 q.2} ν := by
  let : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn pWin
  let : PolishSpace Loop := loop_polish
  let : StandardBorelSpace ChartCode := chartCode_standard
  let : StandardBorelSpace HalfCode := by infer_instance
  let : StandardBorelSpace chartGood := P991.Gap1_of.standardBorel
  let : StandardBorelSpace halfGood := measurable_halfGood.standardBorel
  have h1 := S26TR11.null_bad (Q := ν) (f := id) aemeasurable_id measurable_match
  have h2 := S26TR11.null_bad (Q := ν) (f := id) aemeasurable_id measurable_atlas
  convert h1.compl.union h2 using 1
  ext q
  exact or_congr Iff.rfl ⟨fun ⟨f, w, h⟩ => ⟨(f, w), h⟩, fun ⟨⟨f, w⟩, h⟩ => ⟨f, w, h⟩⟩

theorem failure_coded (n : ℕ) (a b : ℝ) :
    P719.failure (fun h L => ¬ CodedRegular h L ∨ CodedAtlas h L) n a b =
      P719.failure HasAtlas n a b := by
  ext y
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun hi =>
    and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  exact (atlas_iff_coded hi.1 hi.2.1 hi.2.2).symm

theorem GapMeasurable_of : CriticalFK.P892.GapMeasurable := by
  intro n a b ha hab μ hμ
  rw [← failure_coded n a b]
  exact P993.Gap3_of _ (fun ν hν => coded_null ν) n a b ha hab μ hμ

end CriticalFK.P1048

#print axioms CriticalFK.P1048.GapMeasurable_of
