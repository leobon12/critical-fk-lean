import CriticalFK.S01StatementsInterfaces
import MoT.S03F1
import IGBlueprint.Lib.N25_2Plane

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P40

theorem wholePlaneLaw_normalized :
    LQGMetric.IsNormalizedWPGFF id S01.wholePlaneLaw :=
  (MoT.S03F1.gauss_circ_iff measurable_id).mp
    (MoT.S03F1.isGauss_id.mpr (MoT.S03F1.isGaussField_pin .plane
      MoT.S03F1.circ_pin.1))

theorem exists_pin (U : Window) (hU : (points U).Nonempty) :
    ∃ ρ : Test U, (∫ z : ℂ, ρ z) = 1 := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp U.isOpen z hz
  let f : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_⟩,
    f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  exact (Metric.closedBall_subset_ball (by dsimp [f]; linarith)).trans hb

theorem measurable_pin {U : Window} (ρ : Test U) : Measurable (S01.pin ρ) :=
  IGBlueprint.Lib.N25_2.measurable_shiftMap.comp
    (measurable_id.prodMk (LQGMetric.measurable_distOn_apply ρ).neg)

theorem measurable_pin_restrict {U V : Window} (hVU : V ≤ U) (ρ : Test V) :
    Measurable (fun h : Fld U => S01.pin ρ (restrictField V h)) :=
  (measurable_pin ρ).comp (IGBlueprint.Lib.N2_3R.measurable_restrictField hVU)

theorem ReferenceObjects_of : CriticalFK.S01.ReferenceObjects :=
  ⟨by unfold S01.wholePlaneLaw; infer_instance, wholePlaneLaw_normalized.1, exists_pin,
    fun _ _ hVU ρ => measurable_pin_restrict hVU ρ⟩

end CriticalFK.P40
