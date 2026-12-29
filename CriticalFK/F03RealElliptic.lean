import CriticalFK.F03DeltaDerivative
import CriticalFK.F03SqrtKernel
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma ellipticRoot_ofReal {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    Complex.sqrt (ellipticRadicand (x : ℂ) θ) = (arcSqrt x 1 θ : ℂ) := by
  have hr : ellipticRadicand (x : ℂ) θ = ((x * cos θ ^ 2 + sin θ ^ 2 : ℝ) : ℂ) := by
    simp [ellipticRadicand]
  rw [hr, complexSqrt_ofReal (by positivity)]
  simp only [arcSqrt, one_mul]

lemma complexJplus_ofReal {x : ℝ} (hx : 0 ≤ x) :
    complexJplus (x : ℂ) = (Jplus x : ℂ) := by
  change (2 / (π : ℂ)) * (∫ θ : ℝ in 0..π / 2,
    Complex.sqrt (ellipticRadicand (x : ℂ) θ)) = _
  simp only [ellipticRoot_ofReal hx, intervalIntegral.integral_ofReal,
    Jplus, angleAverage, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]

lemma complexJminus_ofReal {x : ℝ} (hx : 0 ≤ x) :
    complexJminus (x : ℂ) = (Jminus x : ℂ) := by
  change (2 / (π : ℂ)) * (∫ θ : ℝ in 0..π / 2,
    1 / Complex.sqrt (ellipticRadicand (x : ℂ) θ)) = _
  simp only [ellipticRoot_ofReal hx, ← Complex.ofReal_one, ← Complex.ofReal_div]
  rw [intervalIntegral.integral_ofReal]
  simp only [Jminus, angleAverage, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]

lemma angleAverage_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ θ ∈ Icc 0 (π / 2), 0 ≤ f θ)
    (hp : ∃ θ ∈ Icc 0 (π / 2), 0 < f θ) : 0 < angleAverage f := by
  exact mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity)
    hf.continuousOn (fun θ hθ => hn θ ⟨hθ.1.le, hθ.2⟩) hp)

lemma real_elliptic_positivity {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < Jplus x ∧ 0 < Jminus x ∧ 0 < Jminus x - Jplus x ∧
      0 < Jplus x - x * Jminus x := by
  have hu (θ : ℝ) := arcSqrt_pos hx.1 hx.2.le θ
  have huc := arcSqrt_continuous x 1
  have hic := arcSqrt_inv_continuous hx.1 hx.2.le
  have h0 : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by positivity⟩
  have hπ : π / 2 ∈ Icc 0 (π / 2) := ⟨by positivity, le_rfl⟩
  have jp : 0 < Jplus x := angleAverage_pos huc (fun θ _ => (hu θ).le) ⟨0, h0, hu 0⟩
  have jm : 0 < Jminus x := angleAverage_pos hic (fun θ _ => (one_div_pos.mpr (hu θ)).le)
    ⟨0, h0, one_div_pos.mpr (hu 0)⟩
  have he₁ : Jminus x - Jplus x =
      angleAverage (fun θ => (1 - x) * cos θ ^ 2 / arcSqrt x 1 θ) := by
    rw [Jminus, Jplus, ← angleAverage_sub hic huc]
    apply angleAverage_congr
    intro θ _
    have hs := arcSqrt_sq hx.1.le hx.2.le θ
    have ht := cos_sq_add_sin_sq θ
    apply (eq_div_iff (hu θ).ne').mpr
    field_simp [(hu θ).ne']
    nlinarith
  have he₂ : Jplus x - x * Jminus x =
      angleAverage (fun θ => (1 - x) * sin θ ^ 2 / arcSqrt x 1 θ) := by
    rw [Jplus, Jminus, ← angleAverage_mul, ← angleAverage_sub huc (hic.const_mul x)]
    apply angleAverage_congr
    intro θ _
    have hs := arcSqrt_sq hx.1.le hx.2.le θ
    have ht := cos_sq_add_sin_sq θ
    apply (eq_div_iff (hu θ).ne').mpr
    field_simp [(hu θ).ne']
    linear_combination hs + x * ht
  refine ⟨jp, jm, ?_, ?_⟩
  · rw [he₁]
    apply angleAverage_pos (Continuous.div (by fun_prop) huc (fun θ => (hu θ).ne'))
    · intro θ _
      exact div_nonneg (mul_nonneg (sub_pos.mpr hx.2).le (sq_nonneg _)) (hu θ).le
    · exact ⟨0, h0, by simpa using div_pos (sub_pos.mpr hx.2) (hu 0)⟩
  · rw [he₂]
    apply angleAverage_pos (Continuous.div (by fun_prop) huc (fun θ => (hu θ).ne'))
    · intro θ _
      exact div_nonneg (mul_nonneg (sub_pos.mpr hx.2).le (sq_nonneg _)) (hu θ).le
    · exact ⟨π / 2, hπ, by simpa using div_pos (sub_pos.mpr hx.2) (hu (π / 2))⟩

def realDelta (x : ℝ) : ℝ := x * (Jminus x / Jplus x) ^ 2

lemma deltaOfSigma_ofReal {x : ℝ} (hx : 0 ≤ x) :
    deltaOfSigma (x : ℂ) = (realDelta x : ℂ) := by
  simp [deltaOfSigma, realDelta, complexJplus_ofReal hx, complexJminus_ofReal hx]

lemma realDelta_hasDerivAt {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt realDelta
      (Jminus x * (Jplus x - x * Jminus x) * (Jminus x - Jplus x) /
        ((1 - x) * Jplus x ^ 3)) x := by
  have hz : (x : ℂ) ∈ Complex.slitPlane := Or.inl hx.1
  have hp : complexJplus (x : ℂ) ≠ 0 := by
    rw [complexJplus_ofReal hx.1.le]
    exact Complex.ofReal_ne_zero.mpr (real_elliptic_positivity hx).1.ne'
  have h := (deltaOfSigma_hasDerivAt hz hp).differentiableAt.hasDerivAt
  rw [deltaOfSigma_deriv hz (by exact_mod_cast hx.2.ne) hp,
    complexJplus_ofReal hx.1.le, complexJminus_ofReal hx.1.le] at h
  have hd := h.real_of_complex
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx.1] with y hy
  rw [deltaOfSigma_ofReal hy.le, Complex.ofReal_re]

lemma realDelta_deriv_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < deriv realDelta x := by
  rw [(realDelta_hasDerivAt hx).deriv]
  obtain ⟨hp, hm, hmp, hpm⟩ := real_elliptic_positivity hx
  exact div_pos (mul_pos (mul_pos hm hpm) hmp) (mul_pos (sub_pos.mpr hx.2) (pow_pos hp 3))

end CriticalFK.F03
