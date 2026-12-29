import CriticalFK.S05Statements3

/-! P104: the density step of L4.7 and the second clause of L4.7. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CriticalFK.P104
open CriticalFK.S05

theorem isOpen_positiveSplits : IsOpen positiveSplits :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

/-- A set of full measure in the open quadrant meets every ball around a point of it. -/
theorem exists_near {G : Set Split} (h0 : volume (positiveSplits \ G) = 0) {z : Split}
    (hz : z ∈ positiveSplits) {r : ℝ} (hr : 0 < r) : ∃ w ∈ G, dist w z < r := by
  by_contra hne
  push Not at hne
  have hsub : positiveSplits ∩ Metric.ball z r ⊆ positiveSplits \ G := fun w hw =>
    ⟨hw.1, fun hG => (not_lt.2 (hne w hG)) hw.2⟩
  have hpos : 0 < volume (positiveSplits ∩ Metric.ball z r) :=
    (isOpen_positiveSplits.inter Metric.isOpen_ball).measure_pos _ ⟨z, hz, Metric.mem_ball_self hr⟩
  exact hpos.ne' (measure_mono_null hsub h0)

/-- **The density step of L4.7.** No hypotheses. -/
theorem L4_7_denseStarts_of : CriticalFK.S05.L4_7_denseStarts := by
  intro G hG z hz
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose zn hzn hd using fun n => exists_near (hG n).2.2 hz (hr n)
  refine ⟨zn, fun n => ⟨hzn n, hd n⟩, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The second clause of L4.7, from the third clause of `U4_4_splitkernel`. -/
theorem prescribedStart_of (h_split : CriticalFK.S05.U4_4_splitkernel) : PrescribedStartApproximation := by
  intro γ hγ _ hγlim G hG z hz
  obtain ⟨zn, hzn, hznlim⟩ := L4_7_denseStarts_of G hG z hz
  exact ⟨zn, hzn, hznlim, h_split.2.2.1 γ hγ hγlim zn (fun n => (hG n).2.1 (hzn n).1) z hz hznlim⟩

end CriticalFK.P104
