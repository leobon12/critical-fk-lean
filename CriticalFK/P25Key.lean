import CriticalFK.P25Gauss

/-! P25: the characteristic function of the difference of two nested conditional means, with the
weight of the difference of the variances. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal
namespace CriticalFK.P25
open InteractingSLE InteractingSLE.LocalSets

variable {Ω : Type*} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X m₀ m₂ V₀ V₂ : Ω → ℝ}

theorem pull {𝒦 : MeasurableSpace Ω} (h𝒦 : 𝒦 ≤ mΩ) {f W : Ω → ℂ} (hf : Integrable f P)
    (hW : Measurable[𝒦] W) {c : ℝ} (hc : ∀ ω, ‖W ω‖ ≤ c) :
    ∫ ω, W ω * f ω ∂P = ∫ ω, W ω * (P[f | 𝒦]) ω ∂P := by
  have hi : Integrable (fun ω => W ω * f ω) P :=
    hf.bdd_mul (hW.mono h𝒦 le_rfl).aestronglyMeasurable (Eventually.of_forall hc)
  have := condExp_bilin_of_stronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ) (μ := P)
    hW.stronglyMeasurable hi hf
  rw [← integral_condExp h𝒦]
  exact integral_congr_ae this

theorem key (hX : Measurable X) (h₂ : CondGauss 𝒢 P X m₂ V₂) (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {M : ℝ} (hM : ∀ ω, V₂ ω ≤ M) {G : Set Ω} (hG : MeasurableSet[𝒢] G) (l : ℝ) :
    ∫ ω in G, ((Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2) : ℝ) : ℂ) *
      cexp (I * ((l * (m₀ ω - m₂ ω) : ℝ) : ℂ)) ∂P = (P.real G : ℂ) := by
  have hm2 : Measurable[𝒥] m₂ := h₂.meanM.mono h𝒢 le_rfl
  have hGm : MeasurableSet G := h₂.le _ hG
  have hY₀ : Measurable fun ω => X ω - m₀ ω := hX.sub (h₀.meanM.mono h₀.le le_rfl)
  have hY₂ : Measurable fun ω => X ω - m₂ ω := hX.sub (h₂.meanM.mono h₂.le le_rfl)
  set f₀ : Ω → ℂ := fun ω => cexp (I * ((l * (X ω - m₀ ω) : ℝ) : ℂ)) with hf₀
  set f₂ : Ω → ℂ := fun ω => cexp (I * ((l * (X ω - m₂ ω) : ℝ) : ℂ)) with hf₂
  have n1 : ∀ x : ℝ, ‖cexp (I * (x : ℂ))‖ = 1 := fun x => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have i₀ : Integrable f₀ P := (integrable_const (1 : ℝ)).mono'
    (by exact Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => (n1 _).le)
  have i₂ : Integrable f₂ P := (integrable_const (1 : ℝ)).mono'
    (by exact Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => (n1 _).le)
  set w : Ω → ℂ := G.indicator fun ω => ((Real.exp (l ^ 2 * V₂ ω / 2) : ℝ) : ℂ) with hw
  have hwm : Measurable[𝒢] w := (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    ((h₂.varM.const_mul (l ^ 2)).div_const 2))).indicator hG
  have hwb : ∀ ω, ‖w ω‖ ≤ Real.exp (l ^ 2 * M / 2) := fun ω => by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left (hM ω) (sq_nonneg l); linarith)
  set w' : Ω → ℂ := fun ω => w ω * cexp (I * ((l * (m₀ ω - m₂ ω) : ℝ) : ℂ)) with hw'
  have hw'm : Measurable[𝒥] w' := (hwm.mono h𝒢 le_rfl).mul
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((h₀.meanM.sub hm2).const_mul l)).const_mul I))
  have hw'b : ∀ ω, ‖w' ω‖ ≤ Real.exp (l ^ 2 * M / 2) := fun ω => by
    simp only [hw', norm_mul, n1, mul_one]; exact hwb ω
  have e2 := pull h₂.le i₂ hwm hwb
  have e0 := pull h₀.le i₀ hw'm hw'b
  have e : ∀ ω, w' ω * f₀ ω = w ω * f₂ ω := fun ω => by
    simp only [hw', hf₀, hf₂]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [e] at e0
  rw [e2] at e0
  have r2 : ∫ ω, w ω * (P[f₂ | 𝒢]) ω ∂P = (P.real G : ℂ) := by
    have : (fun ω => w ω * (P[f₂ | 𝒢]) ω) =ᵐ[P] G.indicator fun _ => (1 : ℂ) := by
      filter_upwards [h₂.char l] with ω hω
      rw [hω]
      by_cases h : ω ∈ G
      · rw [hw, indicator_of_mem h, indicator_of_mem h, ← Complex.ofReal_mul, ← Real.exp_add]
        rw [show l ^ 2 * V₂ ω / 2 + -(1 / 2) * (l ^ 2 * V₂ ω) = 0 by ring, Real.exp_zero,
          Complex.ofReal_one]
      · rw [hw, indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [integral_congr_ae this, integral_indicator hGm]
    simp
  have r0 : ∫ ω, w' ω * (P[f₀ | 𝒥]) ω ∂P = ∫ ω in G, ((Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2) : ℝ) : ℂ) *
      cexp (I * ((l * (m₀ ω - m₂ ω) : ℝ) : ℂ)) ∂P := by
    rw [← integral_indicator hGm]
    refine integral_congr_ae ?_
    filter_upwards [h₀.char l] with ω hω
    rw [hω]
    by_cases h : ω ∈ G
    · simp only [hw', hw, indicator_of_mem h]
      rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    · simp only [hw', hw, indicator_of_notMem h, zero_mul]
  rw [← r0, ← e0, r2]

/-- Real and imaginary part. -/
theorem key_cos (hX : Measurable X) (h₂ : CondGauss 𝒢 P X m₂ V₂) (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {M : ℝ} (hM : ∀ ω, V₂ ω ≤ M) {G : Set Ω} (hG : MeasurableSet[𝒢] G) (l : ℝ) :
    Integrable (fun ω => Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2)) P ∧
    ∫ ω in G, Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2) * Real.cos (l * (m₀ ω - m₂ ω)) ∂P = P.real G ∧
    ∫ ω in G, Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2) * Real.sin (l * (m₀ ω - m₂ ω)) ∂P = 0 := by
  have hm : Measurable fun ω => m₀ ω - m₂ ω :=
    (h₀.meanM.mono h₀.le le_rfl).sub (h₂.meanM.mono h₂.le le_rfl)
  have hV : Measurable fun ω => V₂ ω - V₀ ω :=
    (h₂.varM.mono h₂.le le_rfl).sub (h₀.varM.mono h₀.le le_rfl)
  have hi : Integrable (fun ω => Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2)) P := by
    refine (integrable_const (Real.exp (l ^ 2 * M / 2))).mono'
      (by exact Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (show V₂ ω - V₀ ω ≤ M by linarith [hM ω, h₀.var0 ω])
      (sq_nonneg l)
    linarith
  have hk := key hX h₂ h₀ h𝒢 hM hG l
  have hic : Integrable (fun ω => ((Real.exp (l ^ 2 * (V₂ ω - V₀ ω) / 2) : ℝ) : ℂ) *
      cexp (I * ((l * (m₀ ω - m₂ ω) : ℝ) : ℂ))) (P.restrict G) := by
    refine (hi.integrableOn (s := G)).mono' (by exact Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hi, ?_, ?_⟩
  · have := congrArg Complex.re hk
    rw [← RCLike.re_eq_complex_re, ← integral_re hic] at this
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul, mul_comm I,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] at this
    exact this
  · have := congrArg Complex.im hk
    rw [← RCLike.im_eq_complex_im, ← integral_im hic] at this
    simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_mul, mul_comm I,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at this
    exact this

end CriticalFK.P25
