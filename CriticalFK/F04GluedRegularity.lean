import CriticalFK.F04GluedCoordinates
import CriticalFK.F04VanishingTail

/-! # The glued path is càdlàg and reaches the corner continuously from the left. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem Compatible.glued_tendsto_corner {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n))
    (hfin : sequenceLifetime v < ⊤) (htail : VanishingTail z v) :
    Tendsto (gluedCoordinates z v) (𝓝[<] (sequenceLifetime v).toNNReal) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := htail (ε / 2) (half_pos hε)
  have hcoe : ((sequenceLifetime v).toNNReal : ℝ≥0∞) = sequenceLifetime v := ENNReal.coe_toNNReal hfin.ne
  have hnt : (v n).1 < (sequenceLifetime v).toNNReal := by
    have h := hv.localTime_lt_lifetime hs n
    rw [← hcoe] at h
    exact_mod_cast h
  filter_upwards [(eventually_gt_nhds hnt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Iio (sequenceLifetime v).toNNReal)] with t hnt htT
  have ht : (t : ℝ≥0∞) < sequenceLifetime v := by
    rw [← hcoe]
    exact_mod_cast htT
  obtain ⟨m, htm⟩ := exists_localTime_gt ht
  rw [hv.gluedCoordinates_eq htm, Prod.dist_eq]
  have hp := (hs m).positive htm.le
  have hb := hn m t hnt.le htm
  change (z + (v m).2.val t).1 + (z + (v m).2.val t).2 ≤ ε / 2 at hb
  simp only [Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero,
    abs_of_pos hp.1, abs_of_pos hp.2, max_lt_iff]
  constructor <;> linarith [hp.1, hp.2]

theorem Compatible.glued_cadlag {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n))
    (hfin : sequenceLifetime v < ⊤) (htail : VanishingTail z v) :
    IsCadlag (gluedCoordinates z v) := by
  have hcoe : ((sequenceLifetime v).toNNReal : ℝ≥0∞) = sequenceLifetime v := ENNReal.coe_toNNReal hfin.ne
  constructor
  · intro t
    change Tendsto (gluedCoordinates z v) (𝓝[>] t) (𝓝 (gluedCoordinates z v t))
    by_cases ht : (t : ℝ≥0∞) < sequenceLifetime v
    · obtain ⟨n, hn⟩ := exists_localTime_gt ht
      have hlocal := ((v n).2.2.continuous_comp
        ((continuous_const (y := z)).add continuous_id)).isRightContinuous t
      rw [hv.gluedCoordinates_eq hn]
      apply hlocal.congr'
      filter_upwards [(eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds] with s hs'
      exact (hv.gluedCoordinates_eq hs').symm
    · rw [gluedCoordinates_after (le_of_not_gt ht)]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs'
      exact (gluedCoordinates_after ((le_of_not_gt ht).trans
        (show (t : ℝ≥0∞) ≤ s by exact_mod_cast hs'.le))).symm
  · intro t
    rcases lt_trichotomy (t : ℝ≥0∞) (sequenceLifetime v) with ht | ht | ht
    · obtain ⟨n, hn⟩ := exists_localTime_gt ht
      obtain ⟨a, ha⟩ := ((v n).2.2.continuous_comp
        ((continuous_const (y := z)).add continuous_id)).2 t
      refine ⟨a, ha.congr' ?_⟩
      filter_upwards [(eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds] with s hs'
      exact (hv.gluedCoordinates_eq hs').symm
    · have he : t = (sequenceLifetime v).toNNReal := by
        apply ENNReal.coe_injective
        exact ht.trans hcoe.symm
      rw [he]
      exact ⟨0, hv.glued_tendsto_corner hs hfin htail⟩
    · have hTt : (sequenceLifetime v).toNNReal < t := by
        rw [← hcoe] at ht
        exact_mod_cast ht
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(eventually_gt_nhds hTt).filter_mono nhdsWithin_le_nhds] with s hs'
      apply Eq.symm
      apply gluedCoordinates_after
      rw [← hcoe]
      exact_mod_cast hs'.le

#print axioms Compatible.glued_cadlag
#print axioms Compatible.glued_tendsto_corner

end CriticalFK.F04.Localization
