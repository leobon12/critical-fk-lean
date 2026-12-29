import CriticalFK.P03AnnularDecay

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open SupercriticalLQGUniqueness
open SupercriticalLQGUniqueness.Uniqueness.Objects
namespace CriticalFK.P03

theorem radius_tendsto : Tendsto (fun n => (radius n : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2)
  simpa only [radius, pow_succ, zero_mul] using h

theorem shortAnnularTraces_of_tendsto {D : LSCMetric} {z : ℂ}
    (h : Tendsto (annularCost D z) atTop (𝓝 0)) : ShortAnnularTraces D z := by
  intro ε η hε hη
  have hr := radius_tendsto.eventually (gt_mem_nhds hε)
  have hl := h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨n, hn, hn'⟩ := (hr.and hl).exists
  refine ⟨radius n, (radius n).2, hn, ?_⟩
  unfold annularCost CorrectedEvent.around at hn'
  simpa only [iInf_lt_iff, exists_prop] using hn'

theorem fixed_point_annuli
    {ξ : Set.Ioi (0 : ℝ)} {D : LQGMetric.DistC → LSCMetric}
    (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : IsNormalizedWholePlaneGFF h P) (z : ℂ) :
    ∀ᵐ ω ∂P, ShortAnnularTraces (D (h ω)) z :=
  (ae_annularCost_tendsto hD P h hh z).mono fun _ hω => shortAnnularTraces_of_tendsto hω

end CriticalFK.P03
