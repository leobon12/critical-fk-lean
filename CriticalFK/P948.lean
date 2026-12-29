import CriticalFK.P948Row
import CriticalFK.P558Plan
import CriticalFK.P967Disks
import CriticalFK.P968Sample
import CriticalFK.P551Marking
import CriticalFK.P1302Borel

/-! P948: the finite comparison, carried to the actual finite joint measures. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal BoundedContinuousFunction
namespace CriticalFK.P948
open I01 P558
attribute [local instance] pathMetric

theorem bound_measurable (c : FiniteChartCode) (C P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => discrepancyBound c C z.1 P z.2 := by
  have h : ∀ i, Measurable fun z : PalmSample × MosaicMarks =>
      |((chartCoordinates c.key z.1 P z.2).e i : ℝ)| := fun i =>
    (measurable_of_countable fun n : ℤ => |(n : ℝ)|).comp ((P1302.coordinates_measurable c P).2 i)
  unfold discrepancyBound
  exact measurable_const.min (((measurable_const.add
    (Finset.measurable_fun_sum _ fun i _ => h i)).div_const P).const_mul C)

/-- **P558.Gap7**, without hypotheses. -/
theorem Gap7_of : CriticalFK.P558.Gap7 := by
  intro Ω _ p F L hp c hc bound b k
  have hP : ∀ j, 0 < p.scale j := fun j => (hp.1.1.2.1 j).1
  have hj : ∀ j, Measurable (finiteJointAt p F c j) :=
    P968.joint_measurable P967.readout_borel P967.cut_borel hp.1 hp.2.1.1 c
  have hmem : ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j :=
    fun j => ae_restrict_mem₀ (P551.ChartMarkingFinite_of Ω p hp.1 c bound j).1
  refine ⟨blockSize c b, blockSize_nonneg c b, fun j => ?_, fun j => ?_⟩
  · have : IsFiniteMeasure (finiteChartMeasure p c bound j) :=
      (P551.ChartMarkingFinite_of Ω p hp.1 c bound j).2
    change ∫ v, scalarError c b k v ∂(finiteChartMeasure p c bound j).map (finiteJointAt p F c j) ≤ _
    rw [integral_map (hj j).aemeasurable (measurable_scalarError c b k).aestronglyMeasurable]
    have hs : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
      ((hp.1.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd
    refine integral_mono_ae ?_ ?_ ?_
    · refine (integrable_const (1 : ℝ)).mono'
        ((measurable_scalarError c b k).comp (hj j)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      have h0 : 0 ≤ scalarError c b k (finiteJointAt p F c j z) :=
        clippedDistance_nonneg _ _ _ _ _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_left _ _
    · refine (integrable_const (1 : ℝ)).mono'
        ((bound_measurable c (blockSize c b) (p.scale j)).comp hs).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      have h0 : 0 ≤ discrepancyBound c (blockSize c b) (p.finite j z.1) (p.scale j) z.2 :=
        le_min zero_le_one (mul_nonneg (blockSize_nonneg c b) (rowError_nonneg c _ (hP j) _))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_left _ _
    · filter_upwards [hmem j] with z hz
      exact min_le_min le_rfl (scalar_close c hc b (p.finite j z.1) (hP j) z.2 hz.2 k)
  · change ∫ v, pathError c b k v ∂(finiteChartMeasure p c bound j).map (finiteJointAt p F c j) = 0
    rw [integral_map (hj j).aemeasurable (measurable_pathError c b k).aestronglyMeasurable]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmem j] with z hz
    exact (clippedDistance_eq_zero _ _ _ _ _).2
      (congrFun (path_eq c hc b (p.finite j z.1) z.2 hz.2) k)

#print axioms Gap7_of
end CriticalFK.P948
