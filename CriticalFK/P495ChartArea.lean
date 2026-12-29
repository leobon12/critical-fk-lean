import CriticalFK.P495RecordCharts
import CriticalFK.P170CutLaw

/-! P495: actual chart extensions transport the normalized disk areas. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S08 ST3

theorem scaleDisk_area (A : ℝ) (d : S04.DiskState) :
    ((scaleDisk A d).2.1 : Measure ℂ) = ENNReal.ofReal A • (d.2.1 : Measure ℂ) := by
  haveI : IsFiniteMeasure (ENNReal.ofReal A • (d.2.1 : Measure ℂ)) :=
    ⟨by simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  exact P91.finiteVersion_coe _

theorem sideDisk_area (z : PairSample) (side : Bool) (t : ℝ) :
    (sideDisk z side t).area = ENNReal.ofReal (z.1.1.1 ^ 2)⁻¹ • ((pairDisk z side).2.1 : Measure ℂ) :=
  scaleDisk_area _ _

theorem record_chart_area {r : CutRecord} (h : RecordGood r) (side : Bool)
    (H : Sphere ≃ₜ Sphere)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z)
    (t : ℝ) :
    ((sideDisk (recordPair r) side t).area.map OnePoint.some).map H =
      ENNReal.ofReal (r.2.1.1.1 ^ 2)⁻¹ •
        (r.1.1.2 : Measure Sphere).restrict (sideDomain r.1.2.2.1 (recordSide r side)) := by
  obtain ⟨M, φ, hM, hd, hi, him, he', hf, hs, ha⟩ := h.cut side
  have hball : ∀ᵐ z ∂(sideDisk (recordPair r) side t).area, z ∈ Metric.ball (0 : ℂ) 1 :=
    ae_iff.2 (h.regular side).2.2.1
  rw [Measure.map_map H.continuous.measurable OnePoint.continuous_coe.measurable]
  calc
    _ = (sideDisk (recordPair r) side t).area.map (closureExtension (r.2.2.1 side)) := by
      apply Measure.map_congr
      filter_upwards [hball] with z hz
      exact he z (Metric.ball_subset_closedBall hz)
    _ = _ := by
      rw [sideDisk_area, Measure.map_smul _ (P170.measurable_closureExtension _).aemeasurable, ha]
      rfl

#print axioms record_chart_area
end CriticalFK.P495
