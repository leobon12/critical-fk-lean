import CriticalFK.F02DomainPrimitives
import CriticalFK.F02Coefficients
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Subtracting the actual Taylor coefficient leaves a kernel with a
single-valued primitive on the punctured indented disc. -/

noncomputable section

open Complex Set Filter
open scoped Topology

namespace CriticalFK.F02

theorem coefficient_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coefficient (dslope f 0) n = coefficient f (n + 1) := by
  have hp := hf.hasFPowerSeriesAt.has_fpower_series_dslope_fslope
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simpa only [coefficient, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_fslope] using hc

theorem hasDerivAt_negative_power_primitive (c : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (-c / (n + 1 : ℂ)) * (w ^ (n + 1))⁻¹)
      (c / z ^ (n + 2)) z := by
  have h := (((hasDerivAt_id z).pow (n + 1)).inv (pow_ne_zero _ hz)).const_mul
    (-c / (n + 1 : ℂ))
  convert! h using 1
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [Nat.cast_add, Nat.cast_one, Pi.pow_apply, Pi.inv_apply, id_eq,
    Nat.add_sub_cancel, mul_one]
  field_simp [hz, hn]
  ring

theorem exists_primitive_residue_kernel {f : ℂ → ℂ} {R θ : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) (n : ℕ) :
    ∃ F : ℂ → ℂ, ∀ z ∈ deltaDomain R θ, z ≠ 0 →
      HasDerivAt F (f z / z ^ (n + 1) - coefficient f n / z) z := by
  have hzero : deltaDomain R θ ∈ 𝓝 (0 : ℂ) :=
    mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
      (ball_subset_deltaDomain hR hθ')
  induction n generalizing f with
  | zero =>
    have hd := (differentiableOn_dslope hzero).mpr hf
    obtain ⟨F, hF⟩ := exists_primitive_deltaDomain hR hθ hθ' hd
    refine ⟨F, fun z hz hn => ?_⟩
    convert! hF z hz using 1
    simp only [coefficient, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, dslope_of_ne _ hn, slope, sub_zero, smul_eq_mul, vsub_eq_sub]
    ring
  | succ n ih =>
    have hd := (differentiableOn_dslope hzero).mpr hf
    obtain ⟨F, hF⟩ := ih hd
    refine ⟨fun z => F z + (-f 0 / (n + 1 : ℂ)) * (z ^ (n + 1))⁻¹,
      fun z hz hn => ?_⟩
    have he := coefficient_dslope (analyticAt_zero_of_delta hR hθ' hf) n
    convert! (hF z hz hn).add (hasDerivAt_negative_power_primitive (f 0) n hn) using 1
    rw [he]
    simp only [dslope_of_ne _ hn, slope, sub_zero, smul_eq_mul, Nat.succ_eq_add_one,
      vsub_eq_sub]
    field_simp [hn]
    ring

end CriticalFK.F02
