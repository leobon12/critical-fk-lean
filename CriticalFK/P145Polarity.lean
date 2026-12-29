import CriticalFK.P145Stopped
import CriticalFK.F04BoundaryPolarity

/-! Point polarity transfers through the exact surviving-prefix laws.
The hitting event is only asserted null measurable, as required for a
projection over all real times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P145
open S07

def stopPath (H : ℝ≥0) (w : RawPath) : RawPath :=
  ⟨F04.stoppedPrefix H w.val, cadlag_stoppedPrefix w.property H⟩

def shiftPath (z : ℝ × ℝ) (w : RawPath) : RawPath :=
  ⟨F04.translatedPath z w, w.property.continuous_comp (continuous_const.add continuous_id)⟩

theorem measurable_stopPath (H : ℝ≥0) : Measurable (stopPath H) :=
  Measurable.subtype_mk ((F04.measurable_stoppedPrefix H).comp measurable_subtype_coe)

theorem measurable_shiftPath (z : ℝ × ℝ) : Measurable (shiftPath z) :=
  Measurable.subtype_mk (F04.measurable_translatedPath z)

theorem measure_ext_path {μ ν : Measure RawPath}
    (h : μ.map (fun w => w.val) = ν.map (fun w => w.val)) : μ = ν := by
  apply Measure.ext
  intro A hA
  change MeasurableSet[MeasurableSpace.comap (fun w : RawPath => w.val) MeasurableSpace.pi] A at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hB,
    ← Measure.map_apply measurable_subtype_coe hB, h]

theorem corner_prefix_cadlag {P : Measure RawPath} {Q : Measure CornerPath}
    {z : ℝ × ℝ} (hQ : IsCornerTransform P z Q) (H : ℝ≥0) :
    (Q.restrict {v | (H : ℝ≥0∞) < v.1}).map (fun v => stopPath H v.2) =
      (P.withDensity (F04.survivingDensity z H)).map (fun w => stopPath H (shiftPath z w)) := by
  apply measure_ext_path
  have hmQ : Measurable (fun v : CornerPath => stopPath H v.2) :=
    (measurable_stopPath H).comp measurable_snd
  have hmP : Measurable (fun w : RawPath => stopPath H (shiftPath z w)) :=
    (measurable_stopPath H).comp (measurable_shiftPath z)
  rw [Measure.map_map measurable_subtype_coe hmQ,
    Measure.map_map measurable_subtype_coe hmP]
  exact hQ.2.2.2 H

def hitsLevel (c : ℝ) : Set RawPath := {w | ∃ t, (w.val t).1 = c}

theorem nullMeasurableSet_hitsLevel (c : ℝ) (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet (hitsLevel c) μ := by
  apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ
    (E := {p : RawPath × ℝ≥0 | (p.1.val p.2).1 = c})
  exact measurableSet_eq_fun F04.measurable_cadlag_evaluation.fst measurable_const

theorem corner_avoids_level_before {P : Measure RawPath} (hP : IsRawCauchyLaw P)
    {Q : Measure CornerPath} {z : ℝ × ℝ} (hQ : IsCornerTransform P z Q)
    {c : ℝ} (hc : c ≠ z.1) (H : ℝ≥0) :
    ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 → ∀ t ≤ H, (v.2.val t).1 ≠ c := by
  letI := hP.1
  letI := hQ.1
  have havoid := F04.Boundary.scalar_avoids_all_times hP.2.1
    (F04.measurable_cadlag_evaluation.comp measurable_swap).fst
    (fun w => w.property.continuous_comp continuous_fst) hP.2.2.2.2.1
    (sub_ne_zero.2 hc)
  have hm : Measurable (fun w : RawPath => stopPath H (shiftPath z w)) :=
    (measurable_stopPath H).comp (measurable_shiftPath z)
  have hmQ : Measurable (fun v : CornerPath => stopPath H v.2) :=
    (measurable_stopPath H).comp measurable_snd
  have he := corner_prefix_cadlag hQ H
  have hn := nullMeasurableSet_hitsLevel c
    ((Q.restrict {v | (H : ℝ≥0∞) < v.1}).map (fun v => stopPath H v.2))
  have hz : ((Q.restrict {v | (H : ℝ≥0∞) < v.1}).map
      (fun v => stopPath H v.2)) (hitsLevel c) = 0 := by
    rw [he] at hn ⊢
    rw [Measure.map_apply₀ hm.aemeasurable hn]
    apply withDensity_absolutelyContinuous
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [havoid] with w hw hhit
    obtain ⟨t, ht⟩ := hhit
    apply (hw.1 (min t H)).1
    change z.1 + (w.val (min t H)).1 = c at ht
    linarith
  have ha := ae_of_ae_map hmQ.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hz)
  have hms : MeasurableSet {v : CornerPath | (H : ℝ≥0∞) < v.1} :=
    measurableSet_lt measurable_const measurable_fst
  filter_upwards [(ae_restrict_iff' hms).1 ha] with v hv hH t ht heq
  apply hv hH
  exact ⟨t, by simpa [stopPath, F04.stoppedPrefix, min_eq_left ht] using heq⟩

/-- A fixed level different from the initial one is never visited before death. -/
theorem corner_avoids_level {P : Measure RawPath} (hP : IsRawCauchyLaw P)
    {Q : Measure CornerPath} {z : ℝ × ℝ} (hQ : IsCornerTransform P z Q)
    {c : ℝ} (hc : c ≠ z.1) :
    ∀ᵐ v ∂Q, ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → (v.2.val t).1 ≠ c := by
  have hn := ae_all_iff.2 (fun n : ℕ =>
    corner_avoids_level_before hP hQ hc (TopologicalSpace.denseSeq ℝ≥0 n))
  filter_upwards [hn, hQ.2.2.1] with v hv hreg t ht
  have ht' : t < v.1.toNNReal := (ENNReal.coe_lt_coe).1
    (by simpa only [ENNReal.coe_toNNReal hreg.2.2.1.ne] using ht)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 ht')
  apply hv n _ t hn.1.le
  simpa only [ENNReal.coe_toNNReal hreg.2.2.1.ne] using ENNReal.coe_lt_coe.2 hn.2

#print axioms corner_avoids_level
end CriticalFK.P145
