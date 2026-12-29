import CriticalFK.P666ScaleCore

noncomputable section
open Filter Set Real
open scoped Topology
namespace CriticalFK.P666
open S21

/-- Positive shifts include the exact ratio, before taking any limit. -/
lemma positive_ratios {s : Scales} (hR : 2 ≤ s.R) {j : ℕ}
    (hr : 0 < s.r j) (hx : 0 < log (s.r j)) (h : ℕ) :
    s.r (j + h) / s.r j = (s.R : ℝ) ^ (-(h : ℤ)) ∧
    s.P (j + h) / s.P j = (s.R : ℝ) ^ (-(h : ℤ)) *
      (1 - h * log s.R / log (s.r j)) := by
  have hs := r_signed s hR j (h : ℤ) (by positivity)
  simp only [← Int.natCast_add, Int.toNat_natCast, Int.cast_natCast] at hs
  have he := shift_exp hR (h : ℤ)
  simp only [Int.cast_natCast] at he
  constructor
  · rw [hs, mul_div_cancel_left₀ _ hr.ne']; exact he
  · have hratio := P398.shift_ratio hr hx ((h : ℝ) * s.g)
    change _ - _ = _ at hratio
    rw [Scales.P, Scales.P, hs]
    rw [← he]
    dsimp only [Scales.g] at hratio ⊢
    linear_combination hratio

/-- E11.1: uniform powers and logs, exact positive ratios and their limit. -/
theorem ScaleBounds_of : CriticalFK.S21.ScaleBounds := by
  intro a ha R hR
  obtain ⟨hδ, -⟩ := exponent_facts ha
  refine ⟨a.exponent.delta / 2, 1, by positivity, zero_lt_one, ?_, ?_⟩
  · intro H
    filter_upwards [sequence_logs ha hR H, ha.2.2.1.eventually_gt_atTop 1]
      with n hn hp j hj
    obtain ⟨hr, hlo, hhi⟩ := hn j hj
    have hx : 0 < log ((a.scale R n).r j) :=
      lt_of_lt_of_le (mul_pos (by positivity) (log_pos hp)) hlo
    refine ⟨?_, hlo, by simpa using hhi, ?_⟩
    · rw [Real.rpow_def_of_pos (by linarith), ← Real.le_log_iff_exp_le hr]
      nlinarith
    · exact mul_pos (mul_pos (by positivity) hr) hx
  · intro h ε hε
    obtain ⟨M, hM0, hM⟩ := P398.shift_close ((h : ℝ) * log R) hε
    filter_upwards [sequence_logs_large ha hR 0 M] with n hn j hj
    obtain ⟨hr, hx⟩ := hn j (by simpa using hj)
    obtain ⟨h1, h2⟩ := positive_ratios hR hr (hM0.trans_le hx) h
    refine ⟨h1, h2, ?_⟩
    have hclose := hM _ hr hx
    have hs := r_signed (a.scale R n) hR j (h : ℤ) (by positivity)
    simp only [← Int.natCast_add, Int.toNat_natCast, Int.cast_natCast] at hs
    rw [Scales.P, Scales.P, hs]
    simpa only [Scales.g, ScaleSequence.scale, ← shift_exp hR (h : ℤ), Int.cast_natCast]
      using hclose.le

/-- Fixed signed shifts, including the uniform integer-rounding error. -/
theorem SignedScaleRatios_of : CriticalFK.S21.SignedScaleRatios := by
  intro a ha R hR h H ε hε
  obtain ⟨M, hM0, hM⟩ := P398.shift_close ((h : ℝ) * log R) hε
  filter_upwards [sequence_logs_large ha hR H (max M (max 5 (5 / ε)))] with n hn j hj hjh
  obtain ⟨hr, hx⟩ := hn j hj
  have hclose := hM _ hr ((le_max_left _ _).trans hx)
  refine ⟨?_, inverse_units hr hε ((le_max_right _ _).trans hx)⟩
  rw [Scales.P, Scales.P, r_signed _ hR j h hjh]
  simpa only [Scales.g, ScaleSequence.scale, ← shift_exp hR h] using hclose

#print axioms ScaleBounds_of
#print axioms SignedScaleRatios_of
end CriticalFK.P666
