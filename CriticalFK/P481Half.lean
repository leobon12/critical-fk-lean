import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! P481: one flag at the ring point, read in the disc, is orientation preserving at one point. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P481

def omg : ℂ := 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I

/-- The position in the reference triangle of the point `z` of the disc (near the positive axis). -/
def posn (κ : ℝ) (z : ℂ) : ℂ := omg + (2 * ‖z‖ / 3 : ℝ) * ((1 / 2 + κ * z.arg : ℝ) - omg)

theorem posn_fderiv (κ : ℝ) : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (posn κ) A (1/2 : ℂ) ∧
    ∀ h, A h = -Complex.I * ((Real.sqrt 3 / 3 * h.re : ℝ) + (2 * κ / 3 * h.im : ℝ) * Complex.I) := by
  have h2 : (1/2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hl : HasFDerivAt Complex.log ((ContinuousLinearMap.toSpanSingleton ℂ ((1/2 : ℂ)⁻¹)).restrictScalars ℝ) (1/2 : ℂ) :=
    (Complex.hasDerivAt_log h2).hasFDerivAt.restrictScalars ℝ
  have hre := Complex.reCLM.hasFDerivAt.comp (1/2 : ℂ) hl
  have him := Complex.imCLM.hasFDerivAt.comp (1/2 : ℂ) hl
  have he := hre.exp
  have hn : (Complex.reCLM ∘ Complex.log) (1/2 : ℂ) = Real.log (1/2) := by
    change (Complex.log (1/2)).re = _
    rw [Complex.log_re]; norm_num
  have ha : (Complex.imCLM ∘ Complex.log) (1/2 : ℂ) = 0 := by
    change (Complex.log (1/2)).im = _
    rw [Complex.log_im, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.arg_ofReal_of_nonneg (by norm_num)]
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp (1/2 : ℂ) (he.const_mul (2/3))
  have h4 := (Complex.ofRealCLM.hasFDerivAt.comp (1/2 : ℂ) ((him.const_mul κ).const_add (1/2))).sub_const omg
  have h5 := (h3.mul h4).const_add omg
  refine ⟨_, h5.congr_of_eventuallyEq ?_, fun h => ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds (show (1/2 : ℂ) ≠ 0 by norm_num)] with z hz
    change posn κ z = omg + ((2/3 * Real.exp (Complex.log z).re : ℝ) : ℂ) *
      (((1/2 + κ * (Complex.log z).im : ℝ) : ℂ) - omg)
    rw [Complex.log_re, Complex.log_im, Real.exp_log (norm_pos_iff.2 hz), posn]
    push_cast; ring
  · have e : ∀ B : ℂ, B = ((2/3 * Real.exp (Complex.log (1/2)).re : ℝ) : ℂ) * ((κ * (h * (1/2 : ℂ)⁻¹).im : ℝ) : ℂ) +
        (((1/2 + κ * (Complex.log (1/2)).im : ℝ) : ℂ) - omg) *
          ((2/3 * (Real.exp (Complex.log (1/2)).re * (h * (1/2 : ℂ)⁻¹).re) : ℝ) : ℂ) →
        B = -Complex.I * ((Real.sqrt 3 / 3 * h.re : ℝ) + (2 * κ / 3 * h.im : ℝ) * Complex.I) := by
      rintro B rfl
      have hn' : (Complex.log (1/2)).re = Real.log (1/2) := hn
      have ha' : (Complex.log (1/2)).im = 0 := ha
      have e1 : h * (1/2 : ℂ)⁻¹ = ((2:ℝ):ℂ) * h := by push_cast; ring
      rw [hn', ha', Real.exp_log (by norm_num), e1, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      apply Complex.ext <;> simp [omg] <;> ring
    exact e _ rfl

theorem half_plane {κ : ℝ} (hκ : 0 < κ) {φ : ℂ → ℂ} {d : ℂ} (hd : d ≠ 0) (hφ : HasDerivAt φ d (posn κ (1/2))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ r > 0, ∀ z : ℂ, 0 < ‖z - 1/2‖ → ‖z - 1/2‖ < r →
      0 < (c * ((φ (posn κ z) - φ (posn κ (1/2))) / (z - 1/2))).re := by
  obtain ⟨A, hA, hA'⟩ := posn_fderiv κ
  have h1 := (hφ.hasFDerivAt.restrictScalars ℝ).comp (1/2 : ℂ) hA
  let α := Real.sqrt 3 / 3
  let β := 2 * κ / 3
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  let γ := min α β
  have hγ : 0 < γ := lt_min hα hβ
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  have h2 := (hasFDerivAt_iff_isLittleO.1 h1).def (show 0 < ‖d‖ * γ / 2 by positivity)
  obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨Complex.I / d, div_ne_zero Complex.I_ne_zero hd, r, hr, fun z hz hzr => ?_⟩
  have h3 := hr2 (by rwa [dist_eq_norm] : dist z (1/2) < r)
  set w := z - 1/2 with hw
  set E := φ (posn κ z) - φ (posn κ (1/2)) with hE
  have h4 : ‖E - d * A w‖ ≤ ‖d‖ * γ / 2 * ‖w‖ := by
    refine le_of_eq_of_le (congrArg norm ?_) h3
    simp only [Function.comp_apply]
    rw [hE]
    congr 1
    simp [mul_comm]
  have hw0 : w ≠ 0 := norm_pos_iff.1 hz
  have e1 : Complex.I / d * (E / w) = ((α * w.re : ℝ) + (β * w.im : ℝ) * Complex.I) / w +
      Complex.I / d * ((E - d * A w) / w) := by
    have e2 : Complex.I * A w = (α * w.re : ℝ) + (β * w.im : ℝ) * Complex.I := by
      rw [hA', ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [← e2]; field_simp; ring
  have h5 : γ ≤ (((α * w.re : ℝ) + (β * w.im : ℝ) * Complex.I) / w).re := by
    have hs : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
    have e3 : (((α * w.re : ℝ) + (β * w.im : ℝ) * Complex.I) / w).re =
        (α * w.re ^ 2 + β * w.im ^ 2) / Complex.normSq w := by
      rw [Complex.div_re]; simp; ring
    rw [e3, le_div_iff₀ hs, Complex.normSq_apply]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left α β) (sq_nonneg w.re),
      mul_le_mul_of_nonneg_right (min_le_right α β) (sq_nonneg w.im)]
  have h6 : ‖Complex.I / d * ((E - d * A w) / w)‖ ≤ γ / 2 := by
    rw [norm_mul, norm_div, norm_div, Complex.norm_I]
    have h7 : ‖E - d * A w‖ / ‖w‖ ≤ ‖d‖ * γ / 2 := (div_le_iff₀ hz).2 h4
    calc 1 / ‖d‖ * (‖E - d * A w‖ / ‖w‖) ≤ 1 / ‖d‖ * (‖d‖ * γ / 2) := by gcongr
      _ = γ / 2 := by field_simp
  rw [e1, Complex.add_re]
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h6)).1
  linarith

#print axioms half_plane
end CriticalFK.P481
