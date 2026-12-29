import CriticalFK.P1507Ratio
import CriticalFK.P1331Plan

/-! P1507: the short-duration excursion estimate `P1331.Gap3`, without hypotheses. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1507
open I01
attribute [local instance] P1331.pathMetric

theorem Gap3_of : CriticalFK.P1331.Gap3 := by
  intro Ω _ p F L hex c _ i hi A _ ε hε δ hδ
  obtain ⟨η, hη, hflat⟩ := flat_dist hδ
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr0
  obtain ⟨a, P₀, ha, H⟩ := ratio (A := A) hη hr0
  refine ⟨a, ha, ?_⟩
  filter_upwards [hex.1.1.1.eventually_ge_atTop P₀] with j hj
  set P := p.scale j
  let Bad : Set (List S08.RawMove) := {u | (u.length : ℝ) / F05.peelingTime P < a ∧
    max ((u.length : ℝ) / F05.peelingTime P) (max |((wordEndpoint u).1 : ℝ) / P|
      |((wordEndpoint u).2 : ℝ) / P|) ≤ A ∧ δ < dist (stepWordPath P u) P1331.zeroPath}
  have h0 : [] ∉ Bad := by
    rintro ⟨-, -, h⟩
    rw [P1331.empty_path, dist_self] at h
    exact absurd h (not_lt.2 hδ.le)
  refine le_trans (reference_bad c P i hi Bad h0 (ENNReal.ofReal r) fun z => ?_)
    ((ENNReal.ofReal_coe_nnreal).le.trans hr.le)
  by_cases hz : |(z.1 : ℝ) / P| ≤ A ∧ |(z.2 : ℝ) / P| ≤ A
  · refine le_trans (ENNReal.tsum_le_tsum fun u => ?_) (H P hj z hz.1 hz.2)
    by_cases hu : wordEndpoint u = z ∧ u ∈ Bad
    · rw [ite_eq_left hu, ite_eq_left]
      exact ⟨hu.1, hu.2.1, fun hf => absurd (hflat P u hf) (not_le.2 hu.2.2.2)⟩
    · rw [ite_eq_right hu]; exact zero_le
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun u => ite_eq_right ?_)) zero_le
    rintro ⟨rfl, -, h, -⟩
    exact hz ⟨(le_max_left _ _).trans ((le_max_right _ _).trans h),
      (le_max_right _ _).trans ((le_max_right _ _).trans h)⟩

end CriticalFK.P1507
