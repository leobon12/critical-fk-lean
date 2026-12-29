import CriticalFK.P40PlaneChart
import CriticalFK.P40MollifierCompare
import CriticalFK.P40ScaleKolm

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric LQGMetric.CircleAvg
open IGBlueprint.Lib
namespace CriticalFK.P40

lemma plane_raw : ∀ᵐ h ∂S01.wholePlaneLaw, N76_1Fin.RawGood h :=
  plane_chart.mono fun _ hh => (N76_1Fin.raw_id hh).circleGood.1

lemma plane_circle_eq_fixed (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ h ∂S01.wholePlaneLaw, quantumCircle h z r = circleAvg h r z := by
  letI := ReferenceObjects_of.1
  let p (n : ℕ) : TestC := circleTest (U := ⊤) z r n - circBump n z r
  let Z (h : PlaneField) := quantumCircle h z r - circleAvg h r z
  have hm : Measurable Z := (measurable_circle _ z r).sub (measurable_circleAvg_left r z)
  have hl : ∀ᵐ h ∂S01.wholePlaneLaw, Tendsto (fun n => h (p n)) atTop (𝓝 (Z h)) := by
    filter_upwards [plane_raw, ae_tendsto_mollAvg wholePlaneLaw_normalized.1 z hr] with h hh ⟨a, ha⟩
    change Tendsto (fun n => h (p n)) atTop (𝓝 (quantumCircle h z r - circleAvg (id h) r z))
    rw [circleAvg_eq_of_tendsto ha]
    convert (hh z r ⟨hr, subset_univ _⟩).sub ha using 1
    funext n
    simp only [p, map_sub, mollAvg_eq, id_eq]
  obtain ⟨v, hv, hz⟩ := exists_gaussianReal_of_ae_tendsto
    (fun n => (measurable_distOn_apply (p n)).aemeasurable) hm.aemeasurable
    (fun n => wholePlane_neutral_law (p n) (comparisonTest_mass z hr n)) hl
  have hv0 : (v : ℝ) = 0 := tendsto_nhds_unique hv (by
    simpa only [Real.coe_toNNReal', max_self] using
      (comparison_variance_limit z hr).max (tendsto_const_nhds (x := (0 : ℝ))))
  have he : v = 0 := NNReal.coe_injective hv0
  have hz0 : ∀ᵐ t ∂S01.wholePlaneLaw.map Z, t = 0 := by
    rw [hz, he]
    simp
  exact (ae_of_ae_map hm.aemeasurable hz0).mono fun h hh => sub_eq_zero.mp hh

/-- Both literal mollifier sequences converge to the same value at every positive circle. -/
def PlaneCircleGood (h : PlaneField) : Prop :=
  ∀ z : ℂ, ∀ r : ℝ, 0 < r →
    Tendsto (fun n => h (circleTest (U := ⊤) z r n)) atTop (𝓝 (circleAvg h r z)) ∧
    Tendsto (fun n => mollAvg h n z r) atTop (𝓝 (circleAvg h r z))

lemma plane_st2_good : ∀ᵐ h ∂S01.wholePlaneLaw,
    ContinuousOn (fun p : ℝ × ℂ => circleAvg h p.1 p.2) (Ioi 0 ×ˢ univ) ∧
    ∀ z r, 0 < r → Tendsto (fun n => mollAvg h n z r) atTop (𝓝 (circleAvg h r z)) := by
  filter_upwards [Scale.ae_tendsto_mollAvgS_circleAvg wholePlaneLaw_normalized.1] with h hh
  refine ⟨hh.1, fun z r hr => ?_⟩
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity))
  simpa only [Function.comp_def, Scale.mollAvgS_dyadic, id_eq] using (hh.2 r hr z).comp ht

abbrev PositiveCircles := {p : ℂ × ℝ // 0 < p.2}

lemma quantum_continuous_positive {h : PlaneField} (hc : N76_1Fin.ChartGood h) :
    Continuous (fun p : PositiveCircles => quantumCircle h p.val.1 p.val.2) :=
  (N76_1Fin.raw_id hc).circleGood.2.comp_continuous continuous_subtype_val
    (fun p => ⟨p.property, subset_univ _⟩)

lemma circleAvg_continuous_positive {h : PlaneField}
    (hh : ContinuousOn (fun p : ℝ × ℂ => circleAvg h p.1 p.2) (Ioi 0 ×ˢ univ)) :
    Continuous (fun p : PositiveCircles => circleAvg h p.val.2 p.val.1) := by
  have hg : Continuous (fun p : PositiveCircles => (p.val.2, p.val.1)) :=
    continuous_subtype_val.snd.prodMk continuous_subtype_val.fst
  exact ContinuousOn.comp_continuous (g := fun p : ℝ × ℂ => circleAvg h p.1 p.2)
    (f := fun p : PositiveCircles => (p.val.2, p.val.1)) hh hg
    (fun p => ⟨p.property, mem_univ _⟩)

lemma ae_planeCircleGood : ∀ᵐ h ∂S01.wholePlaneLaw, PlaneCircleGood h := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense PositiveCircles
  haveI : Countable s := hs.to_subtype
  have he : ∀ᵐ h ∂S01.wholePlaneLaw, ∀ p : s,
      quantumCircle h p.val.val.1 p.val.val.2 = circleAvg h p.val.val.2 p.val.val.1 :=
    ae_all_iff.mpr fun p => plane_circle_eq_fixed _ p.val.property
  filter_upwards [plane_chart, he, plane_st2_good] with h hc he hh
  have hall : (fun p : PositiveCircles => quantumCircle h p.val.1 p.val.2) =
      (fun p : PositiveCircles => circleAvg h p.val.2 p.val.1) :=
    Continuous.ext_on hd (quantum_continuous_positive hc)
      (circleAvg_continuous_positive hh.1) (fun p hp => he ⟨p, hp⟩)
  intro z r hr
  refine ⟨?_, hh.2 z r hr⟩
  have heq := congrFun hall ⟨(z, r), hr⟩
  rw [← heq]
  exact (N76_1Fin.raw_id hc).circleGood.1 z r ⟨hr, subset_univ _⟩

end CriticalFK.P40
