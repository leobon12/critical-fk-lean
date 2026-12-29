import CriticalFK.P328
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! P327: compactness and preservation of positive endpoint advance. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P327
open S15

theorem closed_flow_set {K : Set ℂ} (hK : IsClosed K) (δ : ℝ) :
    IsClosed {γ : Curve ℂ | range γ ⊆ K ∧
      δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)} := by
  have hr : IsClosed {γ : Curve ℂ | range γ ⊆ K} := by
    simp only [range_subset_iff, ofPred_forall]
    exact isClosed_iInter fun t => hK.preimage (continuous_eval_const t)
  exact hr.inter (isClosed_le continuous_const
    ((continuous_eval_const _).dist (continuous_eval_const _)))

theorem clock_endpoints (f : Time ≃ₜ Time) (hf : IncreasingClock f) :
    f ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      f ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := by
  let e : Time ≃o Time := { f.toEquiv with map_rel_iff' := hf.le_iff_le }
  exact ⟨e.map_bot, e.map_top⟩

theorem retimed_flow {Q : Measure (Curve ℂ)} {K : Set ℂ} {δ : ℝ}
    (hK : IsClosed K) (hQ : FlowIn Q K δ) : FlowIn (Q.map retimedPath) K δ := by
  have := hQ.1
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_apply P328.measurable_retimed (closed_flow_set hK δ).measurableSet]
  apply le_antisymm prob_le_one
  rw [← hQ.2]
  apply measure_mono
  intro γ hγ
  obtain ⟨f, hf, -, -, he⟩ := P328.retime_spec γ
  have hend := clock_endpoints f hf
  change range (retimedPath γ) ⊆ K ∧ _
  rw [he]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hz
    exact hγ.1 (mem_range_self (f t))
  · simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hend.1, hend.2] using hγ.2

/-- The general tightness criterion, with no skeleton hypotheses. -/
theorem U8_5_tight_criterion_of : S15.U8_5_tight_criterion := by
  intro Q K δ hK hδ hQ hb
  have ht := P328.U8_5_clock_tight_of Q K δ hK hδ hQ hb
  have hf (n : ℕ) := retimed_flow hK.isClosed (hQ n)
  let μ : ℕ → ProbabilityMeasure (Curve ℂ) := fun n => ⟨(Q n).map retimedPath, (hf n).1⟩
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro ν ⟨p, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, -, j, hj, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨fun _ => retimedPath, fun _ => P328.measurable_retimed, ?_, ht,
    j, ν, hj, ?_, inferInstance, ?_⟩
  · intro n γ
    obtain ⟨f, hf, -, -, he⟩ := P328.retime_spec γ
    exact ⟨f, hf, he⟩
  · refine ⟨fun n => by have := (hf (j n)).1; infer_instance, inferInstance, ?_⟩
    intro f hcont hbound
    obtain ⟨M, hM⟩ := hbound.exists_norm_le
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
      (BoundedContinuousFunction.ofNormedAddCommGroup f hcont M
        fun x => hM _ (mem_range_self x))
  · apply le_antisymm prob_le_one
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (closed_flow_set hK.isClosed δ)
    have hm : (fun n => (μ (j n) : Measure (Curve ℂ))
        {γ | range γ ⊆ K ∧ δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)}) =
        fun _ => (1 : ℝ≥0∞) := funext fun n => (hf (j n)).2
    simp only [Function.comp_apply] at hp
    rw [hm, limsup_const] at hp
    exact hp

end CriticalFK.P327

#print axioms CriticalFK.P327.U8_5_tight_criterion_of
