import CriticalFK.P95Law
import CriticalFK.P95General

/-! U4.2-ballot: the general packet from P06, and its transfer to the
semicircle averages of the pinned Neumann field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S03F1
open LQGMetric (circleAvg)
open HigherDimLFPP PositiveQMetric
open scoped ENNReal Classical RealInnerProductSpace

namespace CriticalFK.P95

/-- `U4_2_ballot`, without any hypothesis; the exponent of the buffer is three. -/
theorem U4_2_ballot_of : CriticalFK.S04.U4_2_ballot := by
  refine ⟨BallotGeneral_of, ?_⟩
  obtain ⟨C, hC, hb⟩ := BallotGeneral_of √(2 * Real.log 4) (Real.sqrt_nonneg _)
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl 2 (by norm_num)).1
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise 2
  refine ⟨C, hC, 3, fun n hn x hx => ?_⟩
  obtain ⟨s, f, hv, hf, hwalk, horth⟩ := walk hκ (abs_le.2 hx)
  refine ⟨⟨?_⟩, fun y hy j => ?_⟩
  · have := P06.isProbabilityMeasure_endpointTilt hW s f n
    rw [← preimage_univ (f := path x), tilt_eq hW hκ x n hv MeasurableSet.univ, preimage_univ,
      measure_univ]
  · let E : Set (ℕ → ℝ) := P06.ballotEvent (fun i c => 2 * (i : ℝ) - c i) n y j
    have hE : MeasurableSet E := P06.measurableSet_ballotEvent
      (fun i => measurable_const.sub (measurable_pi_apply _)) n y j
    have h1 := hb 2 (ℕ → ℝ) _ LQGDimension.ExistAsm.stdP W hW s f hf.le n hn (hwalk n) (fun i _ => horth i) y hy j
    refine ((tilt_eq hW hκ x n hv hE).trans_le h1).trans (le_of_eq ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    rw [div_eq_mul_inv, Real.rpow_neg hn0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hn0, Real.rpow_one, ← Real.sqrt_eq_rpow]

end CriticalFK.P95
