import CriticalFK.I01StatementsAddressScales
import CriticalFK.P666ScaleCore
import CriticalFK.F14LowerClock

noncomputable section
open Filter Real
open scoped Topology
namespace CriticalFK.P510

lemma clock_atTop : Tendsto (fun p : ℕ => (p : ℝ) / log p) atTop atTop :=
  tendsto_atTop.2 fun M => by
    filter_upwards [F14.logClock_eventually_large (max M 0) (le_max_right _ _)] with p hp
    exact (le_max_left _ _).trans hp

/-- D10.2/E11.1, pp. 171, 197: the budget is `max 1 ⌊(π²/2) p / log p⌋`. -/
theorem SegmentBudgetAsymptotic_of : CriticalFK.I01.SegmentBudgetAsymptotic := by
  have hc : (0 : ℝ) ≤ π ^ 2 / 2 := by positivity
  have hfloor := (tendsto_nat_floor_mul_div_atTop hc).comp clock_atTop
  refine hfloor.congr' ?_
  filter_upwards [clock_atTop.eventually_ge_atTop 1] with p hp
  have hu : F14.timeUnit p = π ^ 2 / 2 * ((p : ℝ) / log p) := by
    simp [F14.timeUnit, mul_div_assoc]
  have h1 : 1 ≤ ⌊F14.timeUnit p⌋₊ := by
    refine Nat.le_floor ?_
    rw [hu, Nat.cast_one]
    nlinarith [pi_gt_three]
  rw [F14.segmentBudget, max_eq_right h1, hu]
  rfl

/-- E11.1, p. 197: the actual sequence satisfies the numerical regime. -/
theorem AddressScaleAdmissible_of : CriticalFK.I01.AddressScaleAdmissible :=
  I01.AddressScaleAdmissible_of SegmentBudgetAsymptotic_of

/-- E11.1, p. 197: polynomial lower bound and comparable logarithms. Only the
first half of `S21.ScaleBounds` is needed, so it is proved here directly. -/
theorem AddressScaleBounds_of : CriticalFK.I01.AddressScaleBounds := by
  intro c s hs R hR
  have ha := AddressScaleAdmissible_of c s hs
  obtain ⟨hδ, -⟩ := P666.exponent_facts ha
  refine ⟨(I01.addressScales c s).exponent.delta / 2, 1, by positivity, zero_lt_one, ?_⟩
  intro H
  filter_upwards [P666.sequence_logs ha hR H, ha.2.2.1.eventually_gt_atTop 1]
    with n hn hp j hj
  obtain ⟨hr, hlo, hhi⟩ := hn j hj
  have hp' : 1 < (s n).pStar := hp
  have hx : 0 < log (((I01.addressScales c s).scale R n).r j) :=
    lt_of_lt_of_le (mul_pos (by positivity) (log_pos hp)) hlo
  refine ⟨?_, hlo, hhi.trans_eq (one_mul _).symm, mul_pos (mul_pos (by positivity) hr) hx⟩
  rw [rpow_def_of_pos (by linarith), ← le_log_iff_exp_le hr, mul_comm]
  exact hlo

/-- E11.1, p. 197: general form of the signed ratios. -/
theorem SignedScaleRatios_of : CriticalFK.S21.SignedScaleRatios := by
  intro a ha R hR h H ε hε
  obtain ⟨M, hM0, hM⟩ := P398.shift_close ((h : ℝ) * log R) hε
  filter_upwards [P666.sequence_logs_large ha hR H (max M (max 5 (5 / ε)))]
    with n hn j hj hjh
  obtain ⟨hr, hx⟩ := hn j hj
  have hclose := hM _ hr ((le_max_left _ _).trans hx)
  refine ⟨?_, P666.inverse_units hr hε ((le_max_right _ _).trans hx)⟩
  rw [S21.Scales.P, S21.Scales.P, P666.r_signed _ hR j h hjh]
  simpa only [S21.Scales.g, S21.ScaleSequence.scale, ← P666.shift_exp hR h] using hclose

/-- E11.1, p. 197: ratios for fixed signed shifts. -/
theorem AddressSignedRatios_of : CriticalFK.I01.AddressSignedRatios :=
  I01.AddressSignedRatios_of AddressScaleAdmissible_of SignedScaleRatios_of

#print axioms SegmentBudgetAsymptotic_of
#print axioms AddressScaleAdmissible_of
#print axioms AddressScaleBounds_of
#print axioms AddressSignedRatios_of
end CriticalFK.P510
