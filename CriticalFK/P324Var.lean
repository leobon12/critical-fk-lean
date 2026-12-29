import CriticalFK.P30Len
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.BoundedVariation

/-! P324: the variation of a Lipschitz curve and the integral of the norm of its derivative. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P324
open CriticalFK.S15 CriticalFK.P30

variable {f : ℝ → ℂ} {K : ℝ≥0}

/-- A chord is at most the integral of the speed. -/
theorem chord_le (hf : LipschitzWith K f) {s t : ℝ} (h : s ≤ t) :
    edist (f t) (f s) ≤ ∫⁻ x in Ico s t, ‖deriv f x‖ₑ := by
  by_cases h0 : f t = f s
  · rw [h0, edist_self]; exact zero_le
  have hv : (0 : ℝ) < ‖f t - f s‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  set v : ℂ := f t - f s with hvd
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ v
  have hL : LipschitzWith (‖L‖₊ * K) (L ∘ f) := L.lipschitzWith.comp hf
  have h1 := (hL.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval
  have h2 := h1.integral_deriv_eq_sub
  have hd : ∀ᵐ x : ℝ, deriv (L ∘ f) x = L (deriv f x) := by
    filter_upwards [hf.ae_differentiableAt_real] with x hx
    exact (L.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv
  have h3 : (L ∘ f) t - (L ∘ f) s = ‖v‖ * ‖v‖ := by
    simp only [Function.comp]
    rw [← map_sub, ← hvd]; exact real_inner_self_eq_norm_mul_norm v
  have h4 : ENNReal.ofReal (‖v‖ * ‖v‖) ≤ ‖v‖ₑ * ∫⁻ x in Ico s t, ‖deriv f x‖ₑ := by
    rw [← h3, ← h2, intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc]
    refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
    rw [← lintegral_const_mul _ (measurable_deriv f).enorm]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [hd] with x hx
    rw [hx, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜 := ℝ) v (deriv f x))
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] at h4
  rw [edist_eq_enorm_sub]
  exact (ENNReal.mul_le_mul_iff_right (by simpa [enorm_eq_zero] using norm_pos_iff.1 hv) enorm_ne_top).1 h4

/-- The variation in a time cell is at most the integral of the speed. -/
theorem variation_cell_le (hf : LipschitzWith K f) (γ : Curve ℂ) (hγ : ∀ t : Time, γ t = f t) (a b : ℝ) :
    eVariationOn γ (cell a b) ≤ ∫⁻ x in Ico a b ∩ Icc 0 1, ‖deriv f x‖ₑ := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hs⟩
  have hu' : Monotone fun i => ((u i : Time) : ℝ) := fun i j h => hu h
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i)) ≤
      ∫⁻ x in Ico ((u 0 : Time) : ℝ) (u m : Time), ‖deriv f x‖ₑ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Ico_union_Ico_eq_Ico (hu' (Nat.zero_le m)) (hu' (Nat.le_succ m)),
        lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
      refine add_le_add ih ?_
      rw [hγ, hγ]; exact chord_le hf (hu' (Nat.le_succ m))
  refine (key n).trans (lintegral_mono_set ?_)
  intro x hx
  exact ⟨⟨(hs 0).1.trans hx.1, hx.2.trans (hs n).2⟩, (u 0).2.1.trans hx.1, hx.2.le.trans (u n).2.2⟩

/-- The integral of the speed is at most the variation. -/
theorem speed_le (hf : LipschitzWith K f) :
    ∫⁻ x in Icc (0 : ℝ) 1, ‖deriv f x‖ₑ ≤ eVariationOn f (Icc 0 1) := by
  have hb : LocallyBoundedVariationOn f univ := hf.lipschitzOnWith.locallyBoundedVariationOn
  set W : ℝ → ℝ := variationOnFromTo f univ 0 with hW
  have hm : Monotone W := fun x y h => variationOnFromTo.monotoneOn hb (mem_univ 0) (mem_univ x) (mem_univ y) h
  have hinc : ∀ x y : ℝ, x ≤ y → ‖f y - f x‖ ≤ W y - W x := by
    intro x y h
    have h1 := variationOnFromTo.add hb (mem_univ 0) (mem_univ x) (mem_univ y)
    have h2 : W y - W x = variationOnFromTo f univ x y := by rw [hW, ← h1]; ring
    rw [h2, variationOnFromTo.eq_of_le f univ h, ← dist_eq_norm, dist_edist]
    refine ENNReal.toReal_mono (hb x y (mem_univ _) (mem_univ _)) ?_
    exact eVariationOn.edist_le f ⟨mem_univ _, right_mem_Icc.2 h⟩ ⟨mem_univ _, left_mem_Icc.2 h⟩
  have hder : ∀ᵐ x : ℝ, ‖deriv f x‖ ≤ deriv W x := by
    filter_upwards [hf.ae_differentiableAt_real, hm.ae_differentiableAt] with x h1 h2
    refine le_of_tendsto_of_tendsto h1.hasDerivAt.tendsto_slope.norm h2.hasDerivAt.tendsto_slope ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_module, slope_def_field, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div]
    rcases lt_or_gt_of_ne hy with h | h
    · rw [abs_of_neg (sub_neg.2 h), ← neg_div_neg_eq (W y - W x), norm_sub_rev, neg_sub (W y)]
      exact div_le_div_of_nonneg_right (hinc y x h.le) (by linarith)
    · rw [abs_of_pos (sub_pos.2 h)]
      exact div_le_div_of_nonneg_right (hinc x y h.le) (by linarith)
  have hmo : MonotoneOn W (uIcc 0 1) := hm.monotoneOn _
  have h1 := hmo.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hm zero_le_one))] at h1
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hmo.intervalIntegrable_deriv
  have h0 : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] deriv W :=
    ae_restrict_of_ae (hder.mono fun x hx => (norm_nonneg _).trans hx)
  calc ∫⁻ x in Icc (0 : ℝ) 1, ‖deriv f x‖ₑ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv W x) := by
        refine lintegral_mono_ae (ae_restrict_of_ae (hder.mono fun x hx => ?_))
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, deriv W x) := (ofReal_integral_eq_lintegral_ofReal hi h0).symm
    _ ≤ ENNReal.ofReal (W 1 - W 0) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        exact ENNReal.ofReal_le_ofReal h1.2
    _ = eVariationOn f (Icc 0 1) := by
        rw [hW, variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le f univ zero_le_one, univ_inter,
          ENNReal.ofReal_toReal]
        have h2 := hb 0 1 (mem_univ _) (mem_univ _)
        rw [univ_inter] at h2; exact h2

end CriticalFK.P324
