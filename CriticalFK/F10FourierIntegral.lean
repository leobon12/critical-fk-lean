import CriticalFK.F10FourierEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Integrating the Fourier envelope and controlling its two remainders. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.F10

theorem raw_charFun_integral_envelope {c δ ρ : ℝ} (hc : 0 < c)
    (hd : 0 < δ) (hd4 : δ ≤ 1 / 4) (hr : 0 ≤ ρ)
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ δ →
      ‖charFun (latticeLaw rawPMF) t‖ ≤ Real.exp (-c * t * Real.log (1 / t)))
    (haway : ∀ t : ℝ, δ ≤ t → t ≤ Real.pi → ‖charFun (latticeLaw rawPMF) t‖ ≤ ρ)
    {n : ℕ} (hn : 2 ≤ n) :
    (∫ t in 0..Real.pi, ‖charFun (latticeLaw rawPMF) t‖ ^ n) ≤
      2 / (c * n * Real.log n) +
        Real.pi * Real.exp (-(c * Real.log 4) * Real.sqrt n) + Real.pi * ρ ^ n := by
  let A := c / 2 * n * Real.log n
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnp : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hA : 0 < A := by dsimp [A]; positivity
  have hf : Continuous (fun t : ℝ => ‖charFun (latticeLaw rawPMF) t‖ ^ n) :=
    continuous_charFun.norm.pow n
  have hg : Continuous (fun t : ℝ => Real.exp (-A * t)) := by fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    (hf.intervalIntegrable 0 Real.pi)
    (((hg.add continuous_const).add continuous_const).intervalIntegrable 0 Real.pi)
    (fun t ht => raw_charFun_power_envelope hc hd hd4 hr hsmall haway
      (show 1 ≤ n by omega) ht.1 ht.2)
  simp only [Pi.add_apply] at hh
  have hg1 : Continuous (fun t : ℝ => Real.exp (-A * t) +
      Real.exp (-(c * Real.log 4) * Real.sqrt n)) := by fun_prop
  have hk1 : Continuous (fun _ : ℝ => Real.exp (-(c * Real.log 4) * Real.sqrt n)) := continuous_const
  have hk2 : Continuous (fun _ : ℝ => ρ ^ n) := continuous_const
  rw [intervalIntegral.integral_add (hg1.intervalIntegrable _ _) (hk2.intervalIntegrable _ _),
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hk1.intervalIntegrable _ _)] at hh
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  have hbound := integral_exponential_bound hA Real.pi
  have heq : 1 / A = 2 / (c * n * Real.log n) := by dsimp [A]; ring
  rw [heq] at hbound
  linarith

theorem sqrt_exponential_remainder {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-d * Real.sqrt n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℝ) d hd).comp hs
  convert! h using 1
  funext n
  dsimp only [Function.comp_apply]
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have he : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      sq_nonneg ((Real.sqrt (n : ℝ)) ^ 2 - (n : ℝ))]
  rw [he]

theorem exponential_remainders_eventually {d ρ : ℝ} (hd : 0 < d)
    (hr : 0 ≤ ρ) (hr1 : ρ < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      Real.exp (-d * Real.sqrt n) ≤ 1 / ((n : ℝ) * Real.log n) ∧
      ρ ^ n ≤ 1 / ((n : ℝ) * Real.log n) := by
  have he := (sqrt_exponential_remainder hd).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hp := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop 2, he, hp] with n hn he hp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hprod : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) hlog
  have hsq : (n : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith)
    nlinarith
  refine ⟨hn, (le_div_iff₀ hprod).mpr ?_, (le_div_iff₀ hprod).mpr ?_⟩
  · have h := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-d * Real.sqrt n)).le
    nlinarith
  · have h := mul_le_mul_of_nonneg_right hsq (pow_nonneg hr n)
    nlinarith

end CriticalFK.F10
