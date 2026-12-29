import CriticalFK.F03EndpointRegularity
import CriticalFK.F03MeanSlopes

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma endpoint_derivative_equations {A B : ℝ → ℝ} {s c : ℝ}
    (hc : c ∈ Ioo cStar s)
    (hA : ∀ q ∈ Ioo cStar s, 0 < A q)
    (hAB : ∀ q ∈ Ioo cStar s, A q < B q)
    (hmean : ∀ q ∈ Ioo cStar s, moment (A q) (B q) 1 = q)
    (hnorm : ∀ q ∈ Ioo cStar s,
      q ^ 2 - A q * B q * moment (A q) (B q) (-1) ^ 2 = 8) :
    deriv A c * meanSlopeA (A c) (B c) + deriv B c * meanSlopeB (A c) (B c) = 1 ∧
    B c * deriv A c * meanSlopeA (A c) (B c) +
      A c * deriv B c * meanSlopeB (A c) (B c) = c / moment (A c) (B c) (-1) := by
  obtain ⟨had, hbd⟩ := endpoints_differentiableAt hc hA hAB hmean hnorm
  have hm := mean_hasDerivAt (hA c hc) (hAB c hc) had.hasDerivAt hbd.hasDerivAt
  have hmi := inverse_mean_hasDerivAt (hA c hc) (hAB c hc) had.hasDerivAt hbd.hasDerivAt
  have he : (fun q => q) =ᶠ[𝓝 c] (fun q => moment (A q) (B q) 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with q hq
    exact (hmean q hq).symm
  have hfirst := (hm.congr_of_eventuallyEq he).unique (hasDerivAt_id c)
  have hd := ((hasDerivAt_id c).fun_pow 2).fun_sub
    ((had.hasDerivAt.mul hbd.hasDerivAt).mul (hmi.fun_pow 2))
  have hn : (fun _ : ℝ => (8 : ℝ)) =ᶠ[𝓝 c]
      (fun q => q ^ 2 - A q * B q * moment (A q) (B q) (-1) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with q hq
    exact (hnorm q hq).symm
  have hsecond := (hd.congr_of_eventuallyEq hn).unique (hasDerivAt_const c (8 : ℝ))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq, Pi.mul_apply] at hsecond
  have him : 0 < moment (A c) (B c) (-1) :=
    (one_div_pos.mpr (sqrt_pos.mpr ((hA c hc).trans (hAB c hc)))).trans_le
      (inverse_mean_lower (hA c hc) (hAB c hc))
  refine ⟨hfirst, ?_⟩
  rw [meanSlopeA_inverse (hA c hc) (hAB c hc), meanSlopeB_inverse (hA c hc) (hAB c hc)]
  apply (eq_div_iff him.ne').mpr
  linear_combination -hsecond / 2

end CriticalFK.F03
