import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! P106: a map which moves the points near infinity by a bounded amount, read in
exponential coordinates, is the identity up to `O(e^{-Re})` in every derivative,
also across the edges of the strip. -/
noncomputable section
open Set Filter Topology Metric Complex
namespace CriticalFK.P106

/-- Cauchy: an exponential bound on a wider strip passes to all derivatives. -/
theorem deriv_decay {E : ℂ → ℂ} {R C : ℝ}
    (hd : DifferentiableOn ℂ E {z | R < z.re})
    (hb : ∀ z : ℂ, R < z.re → ‖E z‖ ≤ C * Real.exp (-z.re)) (k : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z : ℂ, R + 1 < z.re →
      ‖iteratedDeriv k E z‖ ≤ C' * Real.exp (-z.re) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb ((R + 1 : ℝ) : ℂ) (by simp))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  refine ⟨k.factorial * (C * Real.exp (1 / 2)) * 2 ^ k, by positivity, fun z hz => ?_⟩
  have hre : ∀ w ∈ closedBall z (1 / 2), z.re - 1 / 2 ≤ w.re := fun w hw => by
    have h1 := (abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_re] at h1
    linarith [(abs_le.1 h1).1]
  have hsub : closedBall z (1 / 2) ⊆ {z | R < z.re} := fun w hw => by
    show R < w.re
    linarith [hre w hw]
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (F := ℂ) k (f := E) (c := z)
    (R := 1 / 2) (C := C * Real.exp (1 / 2) * Real.exp (-z.re)) (by norm_num)
    ((hd.mono (by rw [closure_ball z (by norm_num)]; exact hsub)).diffContOnCl)
    (fun w hw => by
      have hw' := sphere_subset_closedBall hw
      refine (hb w (hsub hw')).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      linarith [hre w hw'])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]
  ring

/-- The logarithmic error of a map which is a bounded distance from the identity. -/
theorem log_error {Ψ : ℂ → ℂ} {ρ C : ℝ} (hd : DifferentiableOn ℂ Ψ {z | ρ < ‖z‖})
    (hb : ∀ z, ρ < ‖z‖ → ‖Ψ z - z‖ ≤ C) :
    ∃ R C' : ℝ, 0 ≤ C' ∧ DifferentiableOn ℂ (fun w => log (Ψ (exp w) / exp w)) {z | R < z.re} ∧
      (∀ z : ℂ, R < z.re → ‖log (Ψ (exp z) / exp z)‖ ≤ C' * Real.exp (-z.re)) ∧
      ∀ z : ℂ, R < z.re → Ψ (exp z) ≠ 0 ∧ ‖Ψ (exp z) / exp z - 1‖ ≤ 1 / 2 := by
  set B := max (max ρ C) 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBρ : ρ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : C ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hR : ∀ z : ℂ, Real.log (2 * B) < z.re → 2 * B < ‖exp z‖ := fun z hz => by
    rw [norm_exp]; exact (Real.log_lt_iff_lt_exp (by positivity)).1 hz
  have hq : ∀ z : ℂ, Real.log (2 * B) < z.re →
      ‖Ψ (exp z) / exp z - 1‖ ≤ B * Real.exp (-z.re) := fun z hz => by
    have h1 := hR z hz
    rw [div_sub_one (exp_ne_zero z), norm_div, norm_exp, Real.exp_neg, div_eq_mul_inv]
    gcongr
    exact (hb _ (by linarith)).trans hBC
  have hh : ∀ z : ℂ, Real.log (2 * B) < z.re → ‖Ψ (exp z) / exp z - 1‖ ≤ 1 / 2 := fun z hz => by
    refine (hq z hz).trans ?_
    have h1 := hR z hz
    rw [norm_exp] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hne : ∀ z : ℂ, Real.log (2 * B) < z.re → Ψ (exp z) ≠ 0 := fun z hz h0 => by
    have := hh z hz
    rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  refine ⟨Real.log (2 * B), 3 / 2 * B, by positivity, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ⟨hne z hz, hh z hz⟩⟩
  · have h1 := hR z hz
    have h2 : DifferentiableAt ℂ Ψ (exp z) :=
      hd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ρ < ‖exp z‖ by linarith))
    have h3 : DifferentiableAt ℂ (fun w => Ψ (exp w) / exp w) z :=
      (h2.comp z differentiableAt_exp).div differentiableAt_exp (exp_ne_zero z)
    refine (h3.clog ?_).differentiableWithinAt
    refine Or.inl ?_
    have h4 := (abs_re_le_norm _).trans (hh z hz)
    rw [sub_re, one_re] at h4
    linarith [(abs_le.1 h4).1]
  · have h1 := Complex.norm_log_one_add_half_le_self (hh z hz)
    rw [add_sub_cancel] at h1
    calc _ ≤ 3 / 2 * ‖Ψ (exp z) / exp z - 1‖ := h1
      _ ≤ 3 / 2 * (B * Real.exp (-z.re)) := by gcongr; exact hq z hz
      _ = _ := by ring

end CriticalFK.P106
