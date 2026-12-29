import CriticalFK.P53LocalClass
import CriticalFK.P40Reference
import CriticalFK.P40Local
import CriticalFK.P54Local

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01

theorem wholePlane_probability : IsProbabilityMeasure wholePlaneLaw := by
  unfold wholePlaneLaw
  infer_instance

theorem constants_planeLaw (V : Window) (hV : (points V).Nonempty) :
    Gauge.constants.planeLaw V = pinnedReference V (unitTest V) := by
  letI := wholePlane_probability
  letI := Lib.N25_2.isProb_unif
  rw [Lib.N25_2.planeLaw_eq hV (g := Gauge.constants) trivial
    P40.wholePlaneLaw_normalized.1]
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

theorem pin_pin {V : Window} (ρ σ : Test V) (hρ : (∫ z, ρ z) = 1) (h : Fld V) :
    pin ρ (pin σ h) = pin ρ h := P02.centered_shift ρ hρ h _

theorem pinnedReference_pin {V : Window} (ρ σ : Test V) (hρ : (∫ z, ρ z) = 1) :
    (pinnedReference V σ).map (pin ρ) = pinnedReference V ρ := by
  rw [pinnedReference, Measure.map_map (measurable_pin ρ)
    (show Measurable (fun h : Fld ⊤ => pin σ (restrictField V h)) from
      (measurable_pin σ).comp (Lib.N2_3R.measurable_restrictField le_top))]
  simp only [Function.comp_def, pin_pin ρ σ hρ]
  rfl

theorem pinned_gff_equivalent {U V : Window} (hU : Greenian U)
    (hVU : insideCompactly V U) (hV : (points V).Nonempty)
    (ρ : Test V) (hρ : (∫ z, ρ z) = 1) :
    Equivalent ((gffLaw U 0).map (fun h => pin ρ (restrictField V h)))
      (pinnedReference V ρ) := by
  have hsub : V ≤ U := subset_closure.trans hVU.2
  have H := Lib.N25_2.clause_one (g := Gauge.constants) trivial hU
    (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hVU
  rw [constants_planeLaw V hV] at H
  have H' := Lib.N25_2.equivalent_map (measurable_pin ρ) H
  rw [pinnedReference_pin ρ (unitTest V) hρ] at H'
  change Equivalent (((gffLaw U 0).map (fun h => pin (unitTest V) (restrictField V h))).map
    (pin ρ)) _ at H'
  rwa [Measure.map_map (measurable_pin ρ) (P40.measurable_pin_restrict hsub _),
    show (pin ρ ∘ fun h : Fld U => pin (unitTest V) (restrictField V h)) =
      (fun h => pin ρ (restrictField V h)) from funext fun h => pin_pin ρ _ hρ _] at H'

theorem disk_greenian (z : ℂ) {r : ℝ} (hr : 0 < r) : Greenian (diskWindow z r) :=
  ⟨⟨z, Metric.mem_ball_self hr⟩,
    LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball⟩

theorem disk_probability (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw (disk_greenian z hr).2 locallyIntegrableOn_zero

theorem gff_localAC {U : Window} (hU : Greenian U) : LocalAC U (gffLaw U 0) := by
  apply (P40.D2_1_of U (gffLaw U 0)).mpr
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let V : Window := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hxV : x ∈ points V := Metric.mem_ball_self (by linarith)
  have hcl : closure (points V) ⊆ points U :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  have hc : IsCompact (closure (points V)) :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hρ := Lib.N25_2Pin.mass_unitTest ⟨x, hxV⟩
  refine ⟨V, unitTest V, hxV, ⟨subset_closure.trans hcl, hρ, ?_⟩,
    P40.measurable_pin_restrict (subset_closure.trans hcl) _⟩
  exact (pinned_gff_equivalent hU ⟨hc, hcl⟩ ⟨x, hxV⟩ _ hρ).1

theorem disk_localAC (z : ℂ) {r : ℝ} (hr : 0 < r) :
    LocalAC (diskWindow z r) (diskLaw z r) := gff_localAC (disk_greenian z hr)

end CriticalFK.P53
