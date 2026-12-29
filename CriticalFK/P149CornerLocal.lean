import CriticalFK.P149CornerUniqueness
import CriticalFK.P143Transfer
import CriticalFK.P145Selection

/-! Positive left limits and disjoint coordinate jumps on each surviving
compact interval. Projection events are null measurable, not claimed Borel. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

theorem corner_prefix_avoids {P : Measure RawPath} {Q : Measure CornerPath}
    {z : ℝ × ℝ} (hQ : IsCornerTransform P z Q) (H : ℝ≥0)
    {B : Set RawPath}
    (hB : ∀ (μ : Measure RawPath) [IsFiniteMeasure μ], NullMeasurableSet B μ)
    (hraw : ∀ᵐ w ∂P, P145.stopPath H (P145.shiftPath z w) ∉ B) :
    ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 → P145.stopPath H v.2 ∉ B := by
  letI := hQ.1
  have hmQ : Measurable (fun v : CornerPath => P145.stopPath H v.2) :=
    (P145.measurable_stopPath H).comp measurable_snd
  have hmP : Measurable (fun w => P145.stopPath H (P145.shiftPath z w)) :=
    (P145.measurable_stopPath H).comp (P145.measurable_shiftPath z)
  have hn := hB ((Q.restrict {v | (H : ℝ≥0∞) < v.1}).map
    (fun v => P145.stopPath H v.2))
  have hz : ((Q.restrict {v | (H : ℝ≥0∞) < v.1}).map
      (fun v => P145.stopPath H v.2)) B = 0 := by
    rw [P145.corner_prefix_cadlag hQ H] at hn ⊢
    rw [Measure.map_apply₀ hmP.aemeasurable hn]
    exact withDensity_absolutelyContinuous _ _ (measure_eq_zero_iff_ae_notMem.2 hraw)
  exact (ae_restrict_iff' (measurableSet_lt measurable_const measurable_fst)).1
    (ae_of_ae_map hmQ.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hz))

def cornerLocalBad (H : ℝ≥0) : Set RawPath :=
  {w | ∃ t < H, sideLeft (0, w) .left t = 0 ∨ sideLeft (0, w) .right t = 0 ∨
    (sideJump (0, w) .left t ≠ 0 ∧ sideJump (0, w) .right t ≠ 0)}

theorem cornerLocalBad_nullMeasurable (H : ℝ≥0) (μ : Measure RawPath)
    [IsFiniteMeasure μ] : NullMeasurableSet (cornerLocalBad H) μ := by
  apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ
    (E := {p : RawPath × ℝ≥0 | p.2 < H ∧
      (sideLeft (0, p.1) .left p.2 = 0 ∨ sideLeft (0, p.1) .right p.2 = 0 ∨
      (sideJump (0, p.1) .left p.2 ≠ 0 ∧ sideJump (0, p.1) .right p.2 ≠ 0))})
  have hp : Measurable (fun p : RawPath × ℝ≥0 => (((0 : ℝ≥0∞), p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact (measurableSet_lt measurable_snd measurable_const).inter
    ((measurableSet_eq_fun ((P142.measurable_left_joint .left).comp hp)
      measurable_const).union
    ((measurableSet_eq_fun ((P142.measurable_left_joint .right).comp hp)
      measurable_const).union
    (((measurableSet_eq_fun ((P145.measurable_sideJump_joint .left).comp hp)
      measurable_const).compl).inter
    ((measurableSet_eq_fun ((P145.measurable_sideJump_joint .right).comp hp)
      measurable_const).compl))))

theorem side_shiftstop {H t : ℝ≥0} (ht : t < H) (z : ℝ × ℝ)
    (w : RawPath) (a : Side) :
    sideLeft (0, P145.stopPath H (P145.shiftPath z w)) a t =
      coordinate a z + sideLeft (0, w) a t := by
  refine P143.Sh.left (q := H) ?_ (P142.cadlag_side (0, w) a) ht
  intro r hr
  cases a <;> simp [sidePath, coordinate, P145.stopPath, P145.shiftPath,
    F04.stoppedPrefix, F04.translatedPath, min_eq_left hr.le]

theorem jump_shiftstop {H t : ℝ≥0} (ht : t < H) (z : ℝ × ℝ)
    (w : RawPath) (a : Side) :
    sideJump (0, P145.stopPath H (P145.shiftPath z w)) a t =
      sideJump (0, w) a t := by
  unfold sideJump
  rw [side_shiftstop ht]
  cases a <;> simp [sidePath, coordinate, P145.stopPath, P145.shiftPath,
    F04.stoppedPrefix, F04.translatedPath, min_eq_left ht.le]

theorem shiftPath_zero (w : RawPath) : P145.shiftPath 0 w = w := by
  apply Subtype.ext
  funext t
  exact zero_add _

theorem corner_local_regular {P : Measure RawPath} (hP : IsRawCauchyLaw P)
    {Q : Measure CornerPath} {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (hQ : IsCornerTransform P z Q) :
    ∀ᵐ v ∂Q, ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 →
      sideLeft v .left t ≠ 0 ∧ sideLeft v .right t ≠ 0 ∧
        (sideJump v .left t = 0 ∨ sideJump v .right t = 0) := by
  have hh (H : ℝ≥0) : ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 →
      P145.stopPath H v.2 ∉ cornerLocalBad H := by
    apply corner_prefix_avoids hQ H (cornerLocalBad_nullMeasurable H)
    filter_upwards [F04.Boundary.raw_axes_avoided hP hz,
      F04.Jumps.raw_no_common_jumps hP] with w hw hj
    rintro ⟨t, ht, h | h | h⟩
    · rw [side_shiftstop ht] at h
      exact (hw.1 t).2.2.1 h
    · rw [side_shiftstop ht] at h
      exact (hw.1 t).2.2.2 h
    · rw [jump_shiftstop ht, jump_shiftstop ht] at h
      rcases hj t with hl | hr
      · exact h.1 (sub_eq_zero.mpr hl.symm)
      · exact h.2 (sub_eq_zero.mpr hr.symm)
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hh (TopologicalSpace.denseSeq ℝ≥0 n)),
    hQ.2.2.1] with v hv hreg t ht
  have ht' : t < v.1.toNNReal := ENNReal.coe_lt_coe.1
    (by simpa only [ENNReal.coe_toNNReal hreg.2.2.1.ne] using ht)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 ht')
  have hnT : ((TopologicalSpace.denseSeq ℝ≥0 n) : ℝ≥0∞) < v.1 := by
    simpa only [ENNReal.coe_toNNReal hreg.2.2.1.ne] using ENNReal.coe_lt_coe.2 hn.2
  have hnot := hv n hnT
  have heL := side_shiftstop hn.1 (0, 0) v.2 .left
  have heR := side_shiftstop hn.1 (0, 0) v.2 .right
  have hjL := jump_shiftstop hn.1 (0, 0) v.2 .left
  have hjR := jump_shiftstop hn.1 (0, 0) v.2 .right
  simp only [show ((0, 0) : ℝ × ℝ) = 0 from rfl, shiftPath_zero, coordinate,
    zero_add] at heL heR hjL hjR
  have hbad : ¬ (sideLeft v .left t = 0 ∨ sideLeft v .right t = 0 ∨
      (sideJump v .left t ≠ 0 ∧ sideJump v .right t ≠ 0)) := by
    intro hbad
    apply hnot
    refine ⟨t, hn.1, ?_⟩
    rw [heL, heR, hjL, hjR]
    exact hbad
  tauto

end CriticalFK.P149
