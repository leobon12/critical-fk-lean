import IGBlueprint.Lib.N59_2FinSob
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.S04Path

noncomputable section
open MeasureTheory Set Filter Topology SchwartzMap IGBlueprint
open scoped ENNReal NNReal Real FourierTransform ContDiff LineDeriv InnerProductSpace

namespace CriticalFK.P11

def planeEnergy (φ : PlaneTest) : ℝ :=
  ∫ z : ℂ, φ z ^ 2 + (fderiv ℝ (fun w => φ w) z 1) ^ 2 +
    (fderiv ℝ (fun w => φ w) z Complex.I) ^ 2

theorem fourier_energy_bound (φ : PlaneTest) {s : ℝ} (_hs : 0 ≤ s) (hs1 : s ≤ 1) :
    InteractingSLE.Sobolev.sobolevSq s φ ≤ ENNReal.ofReal (planeEnergy φ) := by
  let S := InteractingSLE.Sobolev.schwartzCplx φ.contDiff φ.hasCompactSupport
  have hb (ξ : ℂ) :
      ‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 * InteractingSLE.Sobolev.sobWeight s ξ ≤
        ‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 +
          ‖(𝓕 (∂_{(1 : ℂ)} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 +
          ‖(𝓕 (∂_{Complex.I} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 := by
    have hp : (1 + ‖ξ‖ ^ 2) ^ s ≤ 1 + ‖ξ‖ ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖] : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) hs1
    have hn : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Lib.N59_2Fin.norm_fourier_lineDeriv, Lib.N59_2Fin.norm_fourier_lineDeriv]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    have hc : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hx := mul_le_mul_of_nonneg_left hc (sq_nonneg ξ.re)
    have hy := mul_le_mul_of_nonneg_left hc (sq_nonneg ξ.im)
    have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg ‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖)
    dsimp [InteractingSLE.Sobolev.sobWeight]
    simp only [mul_pow, sq_abs]
    rw [hn] at hh
    nlinarith [mul_nonneg (sq_nonneg ‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖)
      (show 0 ≤ ((2 * π) ^ 2 - 1) * (ξ.re ^ 2 + ξ.im ^ 2) by positivity)]
  have hm (f : 𝓢(ℂ, ℂ)) : Measurable fun z => ENNReal.ofReal (‖f z‖ ^ 2) := by
    fun_prop
  have hder (m z : ℂ) : (∂_{m} S) z = ((fderiv ℝ (fun w => φ w) z m : ℝ) : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change (fderiv ℝ (Complex.ofRealCLM ∘ (fun w => φ w)) z) m = _
    rw [fderiv_comp z Complex.ofRealCLM.differentiableAt
      (φ.contDiff.differentiable (by simp)).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  calc
    _ ≤ ∫⁻ ξ : ℂ, ENNReal.ofReal (‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 +
          ‖(𝓕 (∂_{(1 : ℂ)} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 +
          ‖(𝓕 (∂_{Complex.I} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2) := by
      unfold InteractingSLE.Sobolev.sobolevSq
      apply lintegral_mono
      intro ξ
      rw [InteractingSLE.Sobolev.fourier_cplx_eq φ.contDiff φ.hasCompactSupport]
      exact ENNReal.ofReal_le_ofReal (hb ξ)
    _ = ∫⁻ z : ℂ, ENNReal.ofReal (‖S z‖ ^ 2 +
          ‖(∂_{(1 : ℂ)} S) z‖ ^ 2 + ‖(∂_{Complex.I} S) z‖ ^ 2) := by
      simp_rw [ENNReal.ofReal_add (by positivity : 0 ≤ ‖_‖ ^ 2 + ‖_‖ ^ 2) (sq_nonneg _),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rw [lintegral_add_left (by fun_prop),
        lintegral_add_left (by fun_prop), Lib.N59_2Fin.lintegral_plancherel,
        Lib.N59_2Fin.lintegral_plancherel, Lib.N59_2Fin.lintegral_plancherel,
        lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    _ = _ := by
      have hi : Integrable (fun z : ℂ => ‖S z‖ ^ 2 +
          ‖(∂_{(1 : ℂ)} S) z‖ ^ 2 + ‖(∂_{Complex.I} S) z‖ ^ 2) :=
        (((Lib.N59_2Fin.integrable_norm_sq S).add
          (Lib.N59_2Fin.integrable_norm_sq (∂_{(1 : ℂ)} S))).add
          (Lib.N59_2Fin.integrable_norm_sq (∂_{Complex.I} S)))
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun z => by positivity)]
      congr 1
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      change ‖((φ z : ℝ) : ℂ)‖ ^ 2 + _ + _ = _
      simp only [hder, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sobolev_energy_bound (φ : PlaneTest) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    IGBlueprint.sobolevSq s φ ≤ ((2 * π) ^ 2 * (4 * π ^ 2) ^ s) * planeEnergy φ := by
  have he : 0 ≤ planeEnergy φ := integral_nonneg fun _ => by positivity
  have hc : 0 ≤ (2 * π) ^ 2 * (4 * π ^ 2) ^ s := by positivity
  have h : ENNReal.ofReal (Lib.N4_7.sobIG s φ) ≤
      ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ s) * ENNReal.ofReal (planeEnergy φ) :=
    (Lib.N4_7.sobIG_le φ.contDiff φ.hasCompactSupport hs).trans
      (by gcongr; exact fourier_energy_bound φ hs hs1)
  rw [← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc he)).1 h

end CriticalFK.P11
