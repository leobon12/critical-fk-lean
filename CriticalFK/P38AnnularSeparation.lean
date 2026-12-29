import CriticalFK.P38PointSeparation
import CriticalFK.P38WindowDiameter
import IGBlueprint.Lib.N25_1Positive
import Mathlib.MeasureTheory.Measure.Continuity

/-! Separating cells with deterministic inner and outer radii. The event is
Borel in the field. As the inner radius decreases to zero, its failure
probability tends to zero. No whole-plane law is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38

def AnnularCell (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (δ r : ℝ) : Prop :=
  ∃ s : List ℕ, s ≠ [] ∧ ActiveNode U c k s ∧
    Metric.closedBall z δ ⊆ points (nodeState U c k s).1 ∧
    points (nodeState U c k s).1 ⊆ Metric.ball z r

theorem measurableSet_annularCell
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (z : ℂ) (δ r : ℝ) :
    MeasurableSet {p : ℝ × Fld U | AnnularCell U p.1 p.2 z δ r} := by
  simp_rw [AnnularCell, ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  have hm := (measurable_nodeState hF U s).fst
  exact (MeasurableSet.const _).inter
    ((measurableSet_activeNode hF U s).inter
      ((hm (Lib.N2_3.measurableSet_subset_window (isCompact_closedBall z δ))).inter
        (hm (Lib.N25_1.measurableSet_le_window ⟨Metric.ball z r, Metric.isOpen_ball⟩))))

theorem annularCell_mono_inner {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    {δ δ' r : ℝ} (hδ : δ ≤ δ') (h : AnnularCell U c k z δ' r) :
    AnnularCell U c k z δ r := by
  obtain ⟨s, hs, ha, hi, ho⟩ := h
  exact ⟨s, hs, ha, (Metric.closedBall_subset_closedBall hδ).trans hi, ho⟩

theorem annularCell_mono_outer {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    {δ r r' : ℝ} (hr : r ≤ r') (h : AnnularCell U c k z δ r) :
    AnnularCell U c k z δ r' := by
  obtain ⟨s, hs, ha, hi, ho⟩ := h
  exact ⟨s, hs, ha, hi, ho.trans (Metric.ball_subset_ball hr)⟩

theorem s43_ae_exists_annularCell (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∃ δ > (0 : ℝ), AnnularCell U c k z δ r := by
  filter_upwards [s43_ae_branchesShrink h hU c,
    ae_pointAddress_valid h.1 hU c hz] with k hb hv
  obtain ⟨n, hn, hnpos⟩ :=
    ((pointState_eventually_inside_ball hU.2 hb hv hr).and
      (eventually_gt_atTop 0)).exists
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (pointState U c k z n).1.isOpen
    z (hv n).2
  refine ⟨δ / 2, by positivity, pointAddress U c k z n, ?_, (hv n).1,
    (Metric.closedBall_subset_ball (by linarith)).trans hball, ?_⟩
  · intro he
    have hl := pointAddress_length U c k z n
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  · intro w hw
    obtain ⟨w', hw', he⟩ := hn (subset_closure (mem_image_of_mem OnePoint.some hw))
    exact OnePoint.coe_injective he ▸ hw'

theorem s43_annularCell_failure_tendsto (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (gffLaw U (fun _ => c))
      {k | ¬ AnnularCell U c k z (1 / ((n : ℝ) + 1)) r}) atTop (𝓝 0) := by
  let μ := gffLaw U (fun _ => c)
  have : IsProbabilityMeasure μ := P202.isProbability_gff
    (LQGMetric.zbAdmissible_of_isBounded hU.2) c
  let B : ℕ → Set (Fld U) := fun n =>
    {k | ¬ AnnularCell U c k z (1 / ((n : ℝ) + 1)) r}
  have hm (n : ℕ) : MeasurableSet (B n) :=
    ((measurable_const.prodMk measurable_id)
      (measurableSet_annularCell h.1 U z (1 / ((n : ℝ) + 1)) r)).compl
  have hanti : Antitone B := by
    intro m n hmn k hk hcell
    apply hk
    apply annularCell_mono_inner (δ' := 1 / ((m : ℝ) + 1)) _ hcell
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hzB : μ (⋂ n, B n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [s43_ae_exists_annularCell h hU c hz hr] with k hk
    obtain ⟨δ, hδ, hcell⟩ := hk
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    intro hall
    exact (mem_iInter.1 hall n) (annularCell_mono_inner hn.le hcell)
  simpa only [hzB, Function.comp_def, B, μ] using tendsto_measure_iInter_atTop
    (μ := μ) (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩

theorem s43_exists_annularCell_failure_lt (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), (gffLaw U (fun _ => c))
      {k | ¬ AnnularCell U c k z δ r} < ENNReal.ofReal ε := by
  obtain ⟨n, hn⟩ := ((s43_annularCell_failure_tendsto h hU c hz hr).eventually_lt_const
    (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

#print axioms s43_annularCell_failure_tendsto
#print axioms s43_exists_annularCell_failure_lt

end CriticalFK.P38
