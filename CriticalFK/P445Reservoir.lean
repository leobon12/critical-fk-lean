import CriticalFK.S13StatementsArea
import CriticalFK.P82Scaling
import CriticalFK.P188Density
import CriticalFK.P71Disks

/-! P445: the uniform local limit of the residual triangle count at P = B n and
triangle unit 2n (U7.4-reservoir, pp. 126–127), from E3.8 only. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.P445

theorem U7_4_reservoir_of_E3_8 (h1 : CriticalFK.S03.E3_8) :
    CriticalFK.S13.U7_4_reservoir := by
  refine ⟨fun ulo uhi h0 h01 ε hε => ?_, fun p k hk => ?_,
    fun ulo u a h0 hu => ⟨P188.d_nonneg _ _, P188.d_le h0 hu⟩⟩
  · have h := P82.mass_W h1 h0 (show ulo < uhi + 1 by linarith) (half_pos hε)
    obtain ⟨N, hN⟩ := P82.eventually_W.1 h
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn p hp1 hp2 out hpar
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h2 := hN n p ((le_max_left _ _).trans hn) ⟨hp1, by linarith⟩
      (2 * (n : ℤ) - out) (by rw [Int.even_iff] at hpar; simp only; omega)
    have he : (((2 * (n : ℤ) - out : ℤ) : ℝ)) / (2 * (n : ℝ)) =
        1 - (out : ℝ) / (2 * n) := by
      push_cast; field_simp
    simp only [he] at h2
    linarith
  · refine P71.volume_parity_of p k (Or.inr fun h => hk ?_)
    rw [Int.even_iff]; omega

end CriticalFK.P445
