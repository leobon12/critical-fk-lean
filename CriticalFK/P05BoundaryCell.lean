import CriticalFK.P05CircleBrownian
import CriticalFK.P05CircleMoment
import CriticalFK.P05CircleCell
import CriticalFK.P05BoundaryTail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open LQGMetric DFGPS

namespace CriticalFK.P05.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- The probability estimate used for a first failing space-scale cell. -/
theorem circle_cell_tail (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : ℂ,
      ∀ t : ℝ≥0, 0 < t → 4 * ρ = Real.exp (-(t : ℝ)) →
      ∀ L : ℝ, 0 ≤ L → ∀ a : ℝ,
      P {ω | (∀ u ≤ t, H (Real.exp (-(u : ℝ))) w ω - H 1 w ω < L + slope * u) ∧
        a ≤ H (4 * ρ) w ω - H 1 w ω + blockSup H ρ w 1 ω - slope * t} ≤
      ENNReal.ofReal (C * Real.exp ((3 - slope) * L - 3 * a - t) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  have := hh.gaussian.isProbabilityMeasure
  obtain ⟨C, hC, hM⟩ := blockSup_exp_moment hh hH hm 1
  refine ⟨C, hC, fun ρ hρ w t ht hρt L hL a => ?_⟩
  have hb : Measurable (fun ω => -radialPath hH w ω) :=
    ContinuousMap.measurable_iff_eval.2 fun u =>
      ((ContinuousMap.measurable_eval u).comp (measurable_radialPath hH hm w)).neg
  have he : {ω | (∀ u ≤ t, H (Real.exp (-(u : ℝ))) w ω - H 1 w ω < L + slope * u) ∧
        a ≤ H (4 * ρ) w ω - H 1 w ω + blockSup H ρ w 1 ω - slope * t} =
      {ω | (∀ u ≤ t, 0 < L + slope * u + (-radialPath hH w ω) u) ∧
        a ≤ -(-radialPath hH w ω) t + blockSup H ρ w 1 ω - slope * t} := by
    ext ω
    simp only [radialPath, ContinuousMap.neg_apply, ContinuousMap.coe_mk, hρt, neg_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun u hu => ?_, h2⟩ <;>
      have := h1 u hu <;> linarith
  rw [he]
  exact ballot_independent_tail hb (map_neg_radialPath hh hH hm w)
    (blockSup_measurable hH hm hρ w 1) hC (hM ρ hρ w) hL ht a
    (blockSup_independent_stopped_path hh hH hρ w t hρt)

end CriticalFK.P05.Boundary
