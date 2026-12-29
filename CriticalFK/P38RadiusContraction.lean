import CriticalFK.P38RadiusLaw
import CriticalFK.P38CellContainment
import CriticalFK.P38RoundDisks

/-! A nonzero chance of a definite conformal-radius contraction, uniform
over bounded simply connected roots, their interior points and their constant
boundary heights. This is the exit probability in the scale occupation bound. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance MoT.S05M2
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

theorem conformalRadius_unit : conformalRadius (roundWindow 1) 0 = 1 := by
  have hU := roundWindow_boundedDisk (show (0 : ℝ) < 1 by norm_num)
  have hz : (0 : ℂ) ∈ points (roundWindow 1) := mem_ball_self one_pos
  have hf : IsConformalBijection (id : ℂ → ℂ) (ball 0 1)
      (points (cpt (roundWindow 1) 0)) := by
    rw [boundedDisk_component hU hz]
    exact ⟨differentiableOn_id, Set.bijOn_id _⟩
  simpa using conformalRadius_eq_norm_deriv (boundedDisk_disky hU hz) hf rfl

theorem conformalRadius_lt_one_of_compact_inside {V : Window}
    (hV : S43.BoundedDisk V) (hz : (0 : ℂ) ∈ points V)
    (hi : closure (onSphere V) ⊆ onSphere (roundWindow 1)) :
    conformalRadius V 0 < 1 := by
  have hcl : closure (points V) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    obtain ⟨w', hw', he⟩ := hi
      (image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw, rfl⟩)
    exact OnePoint.coe_injective he ▸ hw'
  obtain ⟨w, hw, hmax⟩ := hV.2.isCompact_closure.exists_isMaxOn
    ⟨0, subset_closure hz⟩ (continuous_norm.continuousOn :
      ContinuousOn (fun z : ℂ => ‖z‖) (closure (points V)))
  have hwlt : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hcl hw
  have hb : points (cpt V 0) ⊆ ball (0 : ℂ) ((‖w‖ + 1) / 2) := by
    rw [boundedDisk_component hV hz]
    intro z hz'
    simp only [mem_ball, dist_zero_right]
    exact (hmax (subset_closure hz')).trans_lt (by linarith)
  exact (conformalRadius_le_of_subset_ball (boundedDisk_disky hV hz) hb).trans_lt
    (by linarith)

theorem ae_unit_smallPointCell (h : S43.U6_1a) (c : ℝ) :
    ∀ᵐ k ∂gffLaw (roundWindow 1) (fun _ => c),
      SmallPointCell (roundWindow 1) (rootLayer (roundWindow 1) c k) 0 1 := by
  have hU := roundWindow_boundedDisk (show (0 : ℝ) < 1 by norm_num)
  have hg := (rootLayer_map h.1 hU c).2.2.2.1
  have hr := ae_of_ae_map
    (measurable_id.prodMk (measurable_rootLayer h.1 (roundWindow 1) c)).aemeasurable hg
  filter_upwards [ae_hasPointChild h.1 0 _ hU c,
    ae_cellsInside hU c (rootLayer_map h.1 hU c), hr] with k hk hi hr
  obtain ⟨i, hzi⟩ := hk (mem_ball_self one_pos)
  have hidx := P202.index_of_mem hzi
  exact ⟨i, hzi, conformalRadius_lt_one_of_compact_inside
    (boundedDisk_cell hU hr.1 hr.2.2.1 hidx) hzi (hi i hidx)⟩

theorem root_smallPointCell_probability_heightShift (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c d : ℝ) (z : ℂ) (r : ℝ) :
    (gffLaw U (fun _ => c + d)) {k | SmallPointCell U (rootLayer U (c + d) k) z r} =
      (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z r} := by
  have hm : MeasurableSet {k : Fld U | SmallPointCell U (rootLayer U (c + d) k) z r} :=
    (measurable_const.prodMk (measurable_rootLayer h.1 U (c + d)))
      (measurableSet_smallPointCell z r)
  rw [← gff_map_fieldHeightEquiv (P202.admissible_of_dirichlet (Or.inl hU)) c d,
    Measure.map_apply (fieldHeightEquiv U d).measurable hm]
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  apply measure_congr
  filter_upwards [s43_twoValued_heightShift h (Or.inl hU) c
    (2 * heightGap) (2 * heightGap) d hg hg (by linarith)] with k hk
  exact propext (smallPointCell_congr hk.1 z r)

theorem root_radius_probability_unit (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {z : ℂ} (hz : z ∈ points U) (c δ : ℝ) :
    (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z
      (δ * conformalRadius U z)} =
    (gffLaw (roundWindow 1) (fun _ => 0))
      {k | SmallPointCell (roundWindow 1) (rootLayer (roundWindow 1) 0 k) 0 δ} := by
  have hunit := roundWindow_boundedDisk (show (0 : ℝ) < 1 by norm_num)
  have hd := boundedDisk_disky hU hz
  have hf : IsConformalBijection (rmap U z) (points (roundWindow 1)) (points U) := by
    change IsConformalBijection (rmap U z) (ball 0 1) (points U)
    simpa only [boundedDisk_component hU hz] using (rmap_norm hd).1
  have he := root_smallPointCell_probability_conformal h hunit hU hf
    (show (0 : ℂ) ∈ points (roundWindow 1) from mem_ball_self one_pos) c δ
  rw [(rmap_norm hd).2.1, conformalRadius_unit, mul_one] at he
  rw [← he]
  simpa only [zero_add] using root_smallPointCell_probability_heightShift h hunit 0 c 0 δ

theorem exists_uniform_radius_contraction (h : S43.U6_1a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧
      ∀ U : Window, S43.BoundedDisk U → ∀ z ∈ points U, ∀ c : ℝ,
        p ≤ (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z
          (q * conformalRadius U z)} := by
  let U := roundWindow 1
  let μ := gffLaw U (fun _ => 0)
  have hU : S43.BoundedDisk U := roundWindow_boundedDisk (by norm_num)
  haveI : IsProbabilityMeasure μ := P202.isProbability_gff
    (LQGMetric.zbAdmissible_of_isBounded hU.2) 0
  have hq : ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      0 < μ {k | SmallPointCell U (rootLayer U 0 k) 0 (q : ℝ)} := by
    by_contra! hn
    have hall : ∀ᵐ k ∂μ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 →
        ¬ SmallPointCell U (rootLayer U 0 k) 0 (q : ℝ) := by
      apply ae_all_iff.2
      intro q
      by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1
      · have hz : μ {k | SmallPointCell U (rootLayer U 0 k) 0 (q : ℝ)} = 0 :=
          le_antisymm (hn q hq.1 hq.2) bot_le
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with k hk _ _
        exact hk
      · exact ae_of_all _ fun _ h0 h1 => (hq ⟨h0, h1⟩).elim
    obtain ⟨k, ⟨i, hi, hc⟩, hk⟩ := ((ae_unit_smallPointCell h 0).and hall).exists
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn
      (show max (conformalRadius (cell U (rootLayer U 0 k) i) 0) 0 < 1 from
        max_lt hc one_pos)
    exact hk q ((le_max_right _ _).trans_lt hq0) hq1
      ⟨i, hi, (le_max_left _ _).trans_lt hq0⟩
  obtain ⟨q, hq0, hq1, hp⟩ := hq
  refine ⟨q, hq0, hq1, _, hp, prob_le_one, ?_⟩
  intro V hV z hz c
  rw [root_radius_probability_unit h hV hz]

#print axioms root_radius_probability_unit
#print axioms exists_uniform_radius_contraction

end CriticalFK.P38
