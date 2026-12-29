import CriticalFK.P164Swallow
import CriticalFK.P142Enumeration
import CriticalFK.F04CornerLifetime

/-! P229: the corner law satisfies its specification (no hypothesis), and the
path is separated from almost every height on compact surviving windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P229

theorem cornerLaw_spec {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    F04.IsCornerTransform S07.rawCauchyLaw z (S07.cornerLaw z) := by
  have h : ∃ Q : Measure S07.CornerPath, S07.IsCornerTransform S07.rawCauchyLaw z Q := by
    obtain ⟨Q, hQ, -⟩ := F04.corner_lifetime_for_raw P164.rawCauchyLaw_spec hz
    exact ⟨Q, hQ⟩
  unfold S07.cornerLaw
  rw [dite_eq_left h]
  exact h.choose_spec

/-- One event for all heights outside a null set, both sides. -/
theorem ae_good_heights {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, ∀ a, ∀ᵐ h : ℝ, P164.Good v (a, h) := by
  have hQ := cornerLaw_spec hz
  have := hQ.1
  have key : ∀ a : S07.Side, ∀ᵐ v ∂S07.cornerLaw z, ∀ᵐ h : ℝ, P164.Good v (a, h) := by
    intro a
    have hm : MeasurableSet {p : S07.CornerPath × ℝ | P164.Good p.1 (a, p.2)} :=
      P164.measurableSet_good.preimage
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [Measure.ae_ae_comm hm]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (S07.coordinate a z))] with h hh
    exact ae_all_iff.mpr fun t =>
      P164.corner_separated P164.rawCauchyLaw_spec hQ a (u := h) (by simpa using hh) _
  filter_upwards [key .left, key .right] with v h1 h2 a
  cases a
  · exact h1
  · exact h2

/-- Two-sided clearance from a good height up to a surviving time. -/
lemma clearance {v : S07.CornerPath} {a : S07.Side} {h : ℝ} (hg : P164.Good v (a, h))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) :
    ∃ ε > (0 : ℝ), (∀ s ≤ t, ε ≤ |S07.sidePath v a s - h|) ∧
      ∀ s ≤ t, 0 < s → ε ≤ |S07.sideLeft v a s - h| := by
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
  obtain ⟨ε, hε, h3, h4⟩ := P164.separated_all (hg q ((ENNReal.coe_lt_coe.mpr hq2).trans h2))
  exact ⟨ε, hε, fun s hs => h3 s (hs.trans_lt hq1), fun s hs => h4 s (hs.trans hq1.le)⟩

end CriticalFK.P229
