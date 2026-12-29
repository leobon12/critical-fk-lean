import CriticalFK.P383HeatCount
import CriticalFK.P383HeatLaw
import CriticalFK.S19StatementsAnalytic1

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P383
open PositiveQMetric AlmostSureLFPP.Exq
open HigherDimLQGMetric (normLGFLaw)
open LQGMetric (heatMollify)

theorem coldCount_le_rawHeatCount {ε t s : ℝ} {g : Distribution 2}
    {f : C(ℂ, ℝ)}
    (hf : ∀ z : ℂ, f z = heatMollify ε (toC g) z - LQGMetric.circleAvg (toC g) 1 0)
    (hc : |LQGMetric.circleAvg (toC g) 1 0| ≤ (t - s) * Real.log ε⁻¹) :
    S19.coldCount ε t f ≤ rawHeatCount ε s g := by
  apply Finset.card_le_card
  intro ij hij
  obtain ⟨hij, w, hw, hlt⟩ := Finset.mem_filter.mp hij
  refine Finset.mem_filter.mpr ⟨hij, w, heatBox_subset_ball hw, ?_⟩
  rw [hf w] at hlt
  have h1 := le_abs_self (LQGMetric.circleAvg (toC g) 1 0)
  have h2 := neg_le_abs (heatMollify ε (toC g) w)
  nlinarith only [hc, hlt, h1, h2]

theorem pinned_count_bound {ε t s η : ℝ} (hε : 0 ≤ ε)
    (Z : Distribution 2 → C(ℂ, ℝ))
    (hZ : ∀ᵐ g ∂normLGFLaw 2, ∀ z : ℂ,
      Z g z = heatMollify ε (toC g) z - LQGMetric.circleAvg (toC g) 1 0) :
    normLGFLaw 2 {g | η < ε * S19.coldCount ε t (Z g)} ≤
      normLGFLaw 2 {g | (t - s) * Real.log ε⁻¹ < |LQGMetric.circleAvg (toC g) 1 0|} +
      normLGFLaw 2 {g | η < ε * (rawHeatCount ε s g : ℝ)} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hZ] with g hg hcount
  by_cases hc : (t - s) * Real.log ε⁻¹ < |LQGMetric.circleAvg (toC g) 1 0|
  · exact Or.inl hc
  · right
    have hn : (S19.coldCount ε t (Z g) : ℝ) ≤ rawHeatCount ε s g := by
      exact_mod_cast coldCount_le_rawHeatCount hg (not_lt.mp hc)
    exact lt_of_lt_of_le hcount (mul_le_mul_of_nonneg_left hn hε)

/-- U10.1: all measurable continuous versions selected by the actual positive
heat test functions satisfy the cold-box estimate. -/
theorem U10_1_coldboxes_of : S19.U10_1_coldboxes := by
  intro Ω _ μ _ h hh X hXm hX t ht _ η hη
  obtain ⟨s, hs, hst⟩ := exists_between ht
  have hraw := rawHeatCount_tendsto hs hη
  have hlog : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hshift : Tendsto (fun ε : ℝ => normLGFLaw 2
      {g | (t - s) * Real.log ε⁻¹ < |LQGMetric.circleAvg (toC g) 1 0|})
      (𝓝[>] 0) (𝓝 0) :=
    (real_tail_tendsto (normLGFLaw 2) measurable_circ).comp
      (hlog.const_mul_atTop (sub_pos.mpr hst))
  have hsum : Tendsto (fun ε =>
      normLGFLaw 2 {g | (t - s) * Real.log ε⁻¹ < |LQGMetric.circleAvg (toC g) 1 0|} +
      normLGFLaw 2 {g | η < ε * (rawHeatCount ε s g : ℝ)}) (𝓝[>] 0) (𝓝 0) := by
    simpa using hshift.add hraw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  obtain ⟨Z, hZm, hlaw, hZe⟩ := heat_law_transfer μ h hh hε (X ε) (hX ε hε)
  have hB : MeasurableSet {f : C(ℂ, ℝ) | η < ε * (S19.coldCount ε t f : ℝ)} :=
    measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_from_nat : Measurable
        (fun n : ℕ => (n : ℝ))).comp (measurable_coldCount ε t)))
  have he : μ {ω | η < ε * S19.coldCount ε t (X ε ω)} =
      normLGFLaw 2 {g | η < ε * S19.coldCount ε t (Z g)} := by
    have heq := congrArg (fun ν : Measure C(ℂ, ℝ) =>
      ν {f | η < ε * (S19.coldCount ε t f : ℝ)}) hlaw
    rw [Measure.map_apply (hXm ε) hB, Measure.map_apply hZm hB] at heq
    exact heq
  rw [he]
  exact pinned_count_bound hε.le Z hZe

end CriticalFK.P383
