import CriticalFK.F03Arcsine

noncomputable section
open Real

namespace CriticalFK.F03

theorem eta_formula {A B c : ℝ} (hA : 0 < A) (hAB : A < B)
    (hc : 0 < c) (hmean : moment A B 1 = c) :
    c / moment A B (-1) = c ^ 2 / (Jplus (A / B) * Jminus (A / B)) := by
  obtain ⟨hm, hi⟩ := scaled_moments hA hAB
  have hb : 0 < sqrt B := sqrt_pos.mpr (hA.trans hAB)
  have hmi : 0 < moment A B (-1) :=
    (one_div_pos.mpr hb).trans_le (inverse_mean_lower hA hAB)
  have hjp : Jplus (A / B) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    linarith
  have hjm : Jminus (A / B) ≠ 0 := by
    intro h
    rw [h, zero_div] at hi
    linarith
  rw [← hmean, hm, hi]
  field_simp

end CriticalFK.F03
