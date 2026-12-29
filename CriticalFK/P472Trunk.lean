import CriticalFK.P472Small
import CriticalFK.S07DefsEndpoints

/-! P472, part 37: **the completed trunk** of one good sample is continuous and simple, and ends at the target. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07
open P112 (Marks)
open P106 (Gen)
open P114 (Ma)

variable {h : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

namespace Smp
variable (S : Smp h d g)
include S

theorem q_at {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) : quantumClock 2 d g (completeAt 2 d g t) = t := S.clockOK.at ht

/-- The return time is not inside a tour. -/
theorem not_tour {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) : ¬ InTour g (completeAt 2 d g t) := by
  rintro ⟨j, a, b, e, h1, h2⟩
  have k1 := S.clockOK.exc j a b e _ ⟨h1.le, h2.le⟩
  have k2 := S.clockOK.exc j a b e b ⟨(h1.trans h2).le, le_rfl⟩
  have := S.clockOK.after ht h2
  rw [k2, ← k1, S.q_at ht] at this
  exact lt_irrefl _ this

/-- The trunk clock at the quantum time `t`. -/
theorem trunk_at {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    parentTrace d g (completeAt 2 d g t) = Ma d (trunkAt h (g.clock (completeAt 2 d g t))) := by
  rw [P114.ma_trace S.marks S.crit.gen.tame, (S.crit.tour.off _ (S.not_tour ht)).1, S.crit.tour.trunk]

theorem th_strict : StrictMonoOn (fun t : ℝ≥0 => g.clock (completeAt 2 d g t)) {t | (t : ℝ≥0∞) < duration 2 d g} := by
  intro s hs t ht hst
  have h1 := P103.completeAt_mono 2 d g hst.le ht
  refine lt_of_le_of_ne (S.crit.tour.clock.2.1 h1) fun e => ?_
  rw [← S.eq_iff, S.q_at hs, S.q_at ht] at e
  exact hst.ne (by exact_mod_cast e)

theorem th_onto (y : ℝ≥0) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 d g ∧ g.clock (completeAt 2 d g t) = y := by
  obtain ⟨c1, c2, c3, c4⟩ := S.crit.tour.clock
  obtain ⟨M, hM⟩ := (c4.eventually_ge_atTop y).exists
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le (a := M)) c1.continuousOn ⟨by rw [c3]; exact zero_le, hM⟩
  refine ⟨(quantumClock 2 d g s).toNNReal, S.lt_dur s, ?_⟩
  rw [← hs, ← S.eq_iff, S.q_at (S.lt_dur s), S.coe]

theorem dur_open : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < duration 2 d g} := isOpen_Iio.preimage ENNReal.continuous_coe

theorem th_cont {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) : ContinuousAt (fun t : ℝ≥0 => g.clock (completeAt 2 d g t)) t := by
  refine S.th_strict.continuousAt_of_image_mem_nhds (S.dur_open.mem_nhds ht) ?_
  have : (fun t : ℝ≥0 => g.clock (completeAt 2 d g t)) '' {t | (t : ℝ≥0∞) < duration 2 d g} = univ :=
    eq_univ_of_forall fun y => let ⟨t, h1, h2⟩ := S.th_onto y; ⟨t, h1, h2⟩
  rw [this]; exact univ_mem

theorem trunk_cont {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) : ContinuousAt (fun t => parentTrace d g (completeAt 2 d g t)) t := by
  have h1 : ContinuousAt (fun t : ℝ≥0 => Ma d (trunkAt h (g.clock (completeAt 2 d g t)))) t :=
    (P114.ma_diff S.marks (S.crit.t_half _)).continuousAt.comp (f := fun t : ℝ≥0 => trunkAt h (g.clock (completeAt 2 d g t)))
      (S.crit.t_cont.continuousAt.comp (f := fun t : ℝ≥0 => g.clock (completeAt 2 d g t)) (S.th_cont ht))
  refine h1.congr ?_
  filter_upwards [S.dur_open.mem_nhds ht] with s hs using (S.trunk_at hs).symm

theorem dur_top : duration 2 d g < ⊤ := S.corner.2.1

/-- The trunk tends to the target. -/
theorem trunk_end : Tendsto (fun t => parentTrace d g (completeAt 2 d g t)) (𝓝[<] (duration 2 d g).toNNReal) (𝓝 d.2) := by
  refine (S.crit.trace_far S.marks).comp (tendsto_atTop.2 fun M => ?_)
  have hd : ((duration 2 d g).toNNReal : ℝ≥0∞) = duration 2 d g := ENNReal.coe_toNNReal S.dur_top.ne
  have h1 : (quantumClock 2 d g M).toNNReal < (duration 2 d g).toNNReal := by
    rw [← ENNReal.coe_lt_coe, hd]; exact S.lt_dur M
  filter_upwards [Ioo_mem_nhdsLT h1] with t ht
  have h2 : (t : ℝ≥0∞) < duration 2 d g := by rw [← hd]; exact ENNReal.coe_lt_coe.2 ht.2
  by_contra k
  have h3 := S.mono (not_le.1 k).le
  rw [S.q_at h2, ← S.coe M] at h3
  exact absurd ht.1 (not_lt.2 (by exact_mod_cast h3))

theorem comp_trunk {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    completedTrunk (cutReadout 2 (d, g)) t = parentTrace d g (completeAt 2 d g t) := completedTrunk_before _ _ ht

/-- **The completed trunk.** -/
theorem trunk_simple : CompletedSimpleTrunk (cutReadout 2 (d, g)) := by
  have hd : ((duration 2 d g).toNNReal : ℝ≥0∞) = duration 2 d g := ENNReal.coe_toNNReal S.dur_top.ne
  have hl : (cutReadout 2 (d, g)).exploration.lifetime = duration 2 d g := rfl
  have hlt : ∀ t : ℝ≥0, t < (duration 2 d g).toNNReal → (t : ℝ≥0∞) < duration 2 d g := fun t ht => by
    rw [← hd]; exact ENNReal.coe_lt_coe.2 ht
  have he : completedTrunk (cutReadout 2 (d, g)) (duration 2 d g).toNNReal = d.2 := completedTrunk_after _ _ (by rw [hd]; exact le_of_eq hl)
  unfold CompletedSimpleTrunk
  rw [hl]
  constructor
  · intro t ht
    rcases ht.2.lt_or_eq with h1 | rfl
    · refine ((S.trunk_cont (hlt t h1)).congr ?_).continuousWithinAt
      filter_upwards [S.dur_open.mem_nhds (hlt t h1)] with s hs using (S.comp_trunk hs).symm
    · rw [ContinuousWithinAt, he]
      have : Icc 0 (duration 2 d g).toNNReal ⊆ insert (duration 2 d g).toNNReal (Iio (duration 2 d g).toNNReal) := fun s hs => hs.2.eq_or_lt
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ this)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ (S.trunk_end.congr' ?_)
      · rw [← he]; exact tendsto_pure_nhds _ _
      · filter_upwards [self_mem_nhdsWithin] with s hs using (S.comp_trunk (hlt s hs)).symm
  · intro s hs t ht e
    rcases hs.2.lt_or_eq with h1 | rfl <;> rcases ht.2.lt_or_eq with h2 | rfl
    · rw [S.comp_trunk (hlt s h1), S.comp_trunk (hlt t h2), S.trunk_at (hlt s h1), S.trunk_at (hlt t h2)] at e
      exact S.th_strict.injOn (hlt s h1) (hlt t h2) (S.crit.t_inj (P114.ma_inj S.marks (S.crit.t_half _) (S.crit.t_half _) e))
    · rw [S.comp_trunk (hlt s h1), he] at e
      exact absurd e (P112.trace_ne S.marks S.crit.gen.tame _)
    · rw [S.comp_trunk (hlt t h2), he] at e
      exact absurd e.symm (P112.trace_ne S.marks S.crit.gen.tame _)
    · rfl

end Smp

/-- **The clock of a contour is continuous.** -/
theorem time_cont (v : CornerPath) (a : Side) : Continuous (contourTime v a) := by
  rw [continuous_iff_continuousAt]
  intro u
  refine tendsto_order.2 ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h1 : contourAfter v a s < u := not_le.1 fun k => absurd ((P142.contourTime_le u s).2 k) (not_le.2 hs)
    filter_upwards [Ioi_mem_nhds h1] with w hw
    exact not_le.1 fun k => absurd ((P142.contourTime_le w s).1 k) (not_le.2 hw)
  · obtain ⟨r, h1, h2⟩ := exists_between hs
    obtain ⟨r', h3, h4⟩ := exists_between h1
    have h5 : u ≤ contourAfter v a r' := (P142.contourTime_le u r').1 h3.le
    have h6 : u < contourAfter v a r := h5.trans_lt ((P183.after_lt_before v a h4).trans_le (P183.before_le_after v a r))
    filter_upwards [Iio_mem_nhds h6] with w hw
    exact ((P142.contourTime_le w r).2 (le_of_lt hw)).trans_lt h2

theorem time_end {v : CornerPath} (hv : v.1 < ⊤) (a : Side) : contourTime v a (contourEnd v a) = v.1.toNNReal := by
  have e : contourEnd v a = contourBefore v a v.1.toNNReal := by rw [P142.contourEnd_eq hv, P142.contourBefore_eq]
  rw [e]
  exact P149.contourTime_of_between le_rfl (P183.before_le_after v a _)

end CriticalFK.P472
