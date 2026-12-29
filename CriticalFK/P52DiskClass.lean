import CriticalFK.P52Reference
import CriticalFK.P40Local

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem constants_planeLaw (V : Window) (hV : (points V).Nonempty) :
    Gauge.constants.planeLaw V = pinnedReference V (unitTest V) := by
  haveI := wholePlane_probability
  haveI := Lib.N25_2.isProb_unif
  rw [Lib.N25_2.planeLaw_eq hV (g := Gauge.constants) trivial wholePlane_normalized.1]
  simp_rw [Lib.N25_2Pin.pin_constants_shift hV]
  change ((wholePlaneLaw.map (fun h => InteractingSLE.GFF.restrictDist V (id h))).prod
    (volume.restrict (Icc (0 : ℝ) 1))).map
      ((pin (unitTest V)) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pin _) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  simp only [id_eq]
  rw [Measure.map_map (measurable_pin _) (InteractingSLE.GFF.measurable_restrictDist V)]
  congr 1
  funext h
  rw [Function.comp_apply, Lib.N25_2.restrictField_eq le_top]

theorem gff_localAC {U : Window} (hU : Greenian U) : LocalAC U (gffLaw U 0) := by
  apply (CriticalFK.P40.D2_1_of U (gffLaw U 0)).mpr
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let V : Window := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hxV : x ∈ points V := Metric.mem_ball_self (by linarith)
  have hcl : closure (points V) ⊆ points U := by
    apply (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
    apply (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hVU : V ≤ U := subset_closure.trans hcl
  have hc : IsCompact (closure (points V)) :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  refine ⟨V, unitTest V, hxV, ⟨hVU, Lib.N25_2Pin.mass_unitTest ⟨x, hxV⟩, ?_⟩,
    (measurable_pin _).comp (Lib.N2_3R.measurable_restrictField hVU)⟩
  have he := (Lib.N25_2.clause_one (g := Gauge.constants) trivial hU
    (m := 0) (fun y hy => InnerProductSpace.harmonicAt_const 0) ⟨hc, hcl⟩).1
  rw [constants_planeLaw V ⟨x, hxV⟩] at he
  exact he

theorem disk_greenian (z : ℂ) {r : ℝ} (hr : 0 < r) : Greenian (diskWindow z r) :=
  ⟨⟨z, Metric.mem_ball_self hr⟩,
    LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball⟩

theorem disk_localAC (z : ℂ) {r : ℝ} (hr : 0 < r) :
    LocalAC (diskWindow z r) (diskLaw z r) := gff_localAC (disk_greenian z hr)

theorem disk_probability (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw (disk_greenian z hr).2 locallyIntegrableOn_zero

#print axioms disk_localAC
end CriticalFK.P52
