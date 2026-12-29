import CriticalFK.P38RadiusContraction
import CriticalFK.P38AnnularSeparation

/-! The point cell in the unit disk has a deterministic outer-radius
quantile strictly smaller than one. This estimate is unchanged by adding a
constant to the boundary height. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

def ContainedPointCell (U : Window) (A : Layer) (z : ℂ) (r : ℝ) : Prop :=
  ∃ i, z ∈ points (cell U A i) ∧ points (cell U A i) ⊆ ball z r

theorem measurableSet_containedPointCell (z : ℂ) (r : ℝ) :
    MeasurableSet {p : Window × Layer | ContainedPointCell p.1 p.2 z r} := by
  simp only [ContainedPointCell, ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hc := P202.measurable_cell i
  exact ((hc.prodMk measurable_const) MoT.S05M2.meas_mem).inter
    (hc (Lib.N25_1.measurableSet_le_window ⟨ball z r, isOpen_ball⟩))

theorem containedPointCell_mono {U : Window} {A : Layer} {z : ℂ} {r s : ℝ}
    (hrs : r ≤ s) (h : ContainedPointCell U A z r) : ContainedPointCell U A z s := by
  obtain ⟨i, hi, hb⟩ := h
  exact ⟨i, hi, hb.trans (ball_subset_ball hrs)⟩

theorem containedPointCell_congr {U : Window} {A B : Layer}
    (he : A.trace = B.trace) (z : ℂ) (r : ℝ) :
    ContainedPointCell U A z r ↔ ContainedPointCell U B z r := by
  unfold ContainedPointCell
  simp_rw [(P25.cell_congr he _).2]

theorem ae_unit_containedPointCell (h : S43.U6_1a) (c : ℝ) :
    ∀ᵐ k ∂gffLaw (roundWindow 1) (fun _ => c), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ContainedPointCell (roundWindow 1) (rootLayer (roundWindow 1) c k) 0 ρ := by
  have hU := roundWindow_boundedDisk (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [ae_hasPointChild h.1 0 _ hU c,
    ae_cellsInside hU c (rootLayer_map h.1 hU c)] with k hk hi
  obtain ⟨i, hzi⟩ := hk (mem_ball_self one_pos)
  have hidx := P202.index_of_mem hzi
  let V := cell (roundWindow 1) (rootLayer (roundWindow 1) c k) i
  have hV : Bornology.IsBounded (points V) := hU.2.subset (P202.cell_le' _ _ _)
  have hcl : closure (points V) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    obtain ⟨w', hw', he⟩ := hi i hidx
      (image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw, rfl⟩)
    exact OnePoint.coe_injective he ▸ hw'
  obtain ⟨w, hw, hmax⟩ := hV.isCompact_closure.exists_isMaxOn
    ⟨0, subset_closure hzi⟩ (continuous_norm.continuousOn :
      ContinuousOn (fun z : ℂ => ‖z‖) (closure (points V)))
  have hwlt : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hcl hw
  refine ⟨(‖w‖ + 1) / 2, by positivity, by linarith, i, hzi, ?_⟩
  intro z hz
  simp only [mem_ball, dist_zero_right]
  exact (hmax (subset_closure hz)).trans_lt (by linarith)

theorem root_containedPointCell_failure_heightShift (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c d : ℝ) (z : ℂ) (r : ℝ) :
    (gffLaw U (fun _ => c + d)) {k | ¬ ContainedPointCell U (rootLayer U (c + d) k) z r} =
      (gffLaw U (fun _ => c)) {k | ¬ ContainedPointCell U (rootLayer U c k) z r} := by
  have hm : MeasurableSet {k : Fld U |
      ¬ ContainedPointCell U (rootLayer U (c + d) k) z r} :=
    ((measurable_const.prodMk (measurable_rootLayer h.1 U (c + d)))
      (measurableSet_containedPointCell z r)).compl
  rw [← gff_map_fieldHeightEquiv (P202.admissible_of_dirichlet (Or.inl hU)) c d,
    Measure.map_apply (fieldHeightEquiv U d).measurable hm]
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  apply measure_congr
  filter_upwards [s43_twoValued_heightShift h (Or.inl hU) c
    (2 * heightGap) (2 * heightGap) d hg hg (by linarith)] with k hk
  exact propext (not_congr (containedPointCell_congr hk.1 z r))

theorem unit_containedPointCell_failure_tendsto (h : S43.U6_1a) :
    Tendsto (fun n : ℕ => (gffLaw (roundWindow 1) (fun _ => 0))
      {k | ¬ ContainedPointCell (roundWindow 1) (rootLayer (roundWindow 1) 0 k)
        0 (1 - 1 / ((n : ℝ) + 1))}) atTop (𝓝 0) := by
  let U := roundWindow 1
  let μ := gffLaw U (fun _ => 0)
  have hU : S43.BoundedDisk U := roundWindow_boundedDisk (by norm_num)
  have : IsProbabilityMeasure μ := P202.isProbability_gff
    (LQGMetric.zbAdmissible_of_isBounded hU.2) 0
  let B : ℕ → Set (Fld U) := fun n =>
    {k | ¬ ContainedPointCell U (rootLayer U 0 k) 0 (1 - 1 / ((n : ℝ) + 1))}
  have hm (n : ℕ) : MeasurableSet (B n) :=
    ((measurable_const.prodMk (measurable_rootLayer h.1 U 0))
      (measurableSet_containedPointCell 0 (1 - 1 / ((n : ℝ) + 1)))).compl
  have hanti : Antitone B := by
    intro m n hmn k hk hc
    apply hk
    apply containedPointCell_mono (r := 1 - 1 / ((m : ℝ) + 1)) _ hc
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) 1
  have hzB : μ (⋂ n, B n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [ae_unit_containedPointCell h 0] with k hk
    obtain ⟨ρ, _, hρ, hc⟩ := hk
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - ρ by linarith)
    intro hall
    exact (mem_iInter.1 hall n) (containedPointCell_mono (by linarith) hc)
  simpa only [hzB, Function.comp_def, B, μ] using tendsto_measure_iInter_atTop
    (μ := μ) (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩

theorem exists_unit_containedPointCell_quantile (h : S43.U6_1a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ c : ℝ,
      (gffLaw (roundWindow 1) (fun _ => c))
        {k | ¬ ContainedPointCell (roundWindow 1) (rootLayer (roundWindow 1) c k) 0 ρ}
        < ENNReal.ofReal ε := by
  obtain ⟨n, hn, hn0⟩ := ((unit_containedPointCell_failure_tendsto h).eventually_lt_const
    (ENNReal.ofReal_pos.2 hε) |>.and (eventually_gt_atTop 0)).exists
  refine ⟨1 - 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · have : (0 : ℝ) < n := by exact_mod_cast hn0
    have : 1 / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro c
    have he := root_containedPointCell_failure_heightShift h
      (roundWindow_boundedDisk (by norm_num : (0 : ℝ) < 1)) 0 c 0
      (1 - 1 / ((n : ℝ) + 1))
    simpa only [zero_add] using he.trans_lt hn

#print axioms exists_unit_containedPointCell_quantile

end CriticalFK.P38
