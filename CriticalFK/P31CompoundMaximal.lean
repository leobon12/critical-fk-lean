import CriticalFK.P31CompoundGrid
import CriticalFK.P31CompoundPaths
import CriticalFK.P31CadlagMaximal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem compound_maximal_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {f : ℝ → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : ∀ x, |f x| ≤ b) {T : ℝ≥0} (hT : 0 < T) (u : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, u < compound μ f (N ω) t} P ∧
      P {ω | ∃ t ≤ T, u < compound μ f (N ω) t} ≤
        ENNReal.ofReal (Real.exp (T * ∫ x, (Real.exp (f x) - 1 - f x) ∂μ - u)) := by
  refine cadlag_grid_maximal (fun t => ((measurable_windowSum hf 0 t).comp hm).sub_const _)
    ((compound_good hN hf).mono fun ω hω => cadlag_compound hω μ) hT u ?_
  intro n
  have h := compound_grid hN hm hf hb (T / 2 ^ n) (2 ^ n) u
  have he : (2 : ℝ) ^ n * ((T : ℝ) / (2 : ℝ) ^ n) = T :=
    mul_div_cancel₀ _ (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, ← mul_assoc, he] at h
  refine le_trans (measure_mono_ae ?_) h
  filter_upwards [compound_good hN hf] with ω hω
  rintro ⟨k, hk, hu⟩
  refine ⟨k, hk, ?_⟩
  change u < compound μ f (N ω) (k * (T / 2 ^ n)) at hu
  rw [compound_grid_sum hω μ] at hu
  exact hu.le

lemma compound_mul {μ : Measure ℝ} {η : Measure JumpSpace}
    {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ) (t : ℝ≥0) :
    compound μ (fun x => a * f x) η t = a * compound μ f η t := by
  unfold compound windowSum
  rw [poissonSum_mul (f := fun z : JumpSpace => f z.2) (hf.comp measurable_snd), integral_const_mul]
  ring

lemma cumulant_bernstein {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 ≤ b) (hb3 : b < 3)
    (hbound : ∀ x, |f x| ≤ b) :
    (∫ x, (Real.exp (f x) - 1 - f x) ∂μ) ≤
      (∫ x, (f x) ^ 2 ∂μ) / (2 * (1 - b / 3)) := by
  have hi := integrable_bounded_real (M := μ) hf hbound
  have he := integrable_exp_bounded (M := μ) hf
    (fun x => (le_abs_self _).trans (hbound x))
  have hsq : Integrable (fun x => (f x) ^ 2) μ :=
    integrable_bounded_real (hf.pow_const 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2)
  rw [← integral_div]
  exact integral_mono ((he.sub (integrable_const 1)).sub hi) (hsq.div_const _)
    (fun x => exp_remainder_bound hb hb3 (hbound x))

theorem compound_maximal_chernoff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {f : ℝ → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, |f x| ≤ δ) {T : ℝ≥0} (hT : 0 < T)
    {θ : ℝ} (hθ : 0 < θ) (hθδ : θ * δ < 3) (u : ℝ) :
    P {ω | ∃ t ≤ T, u < compound μ f (N ω) t} ≤
      ENNReal.ofReal (Real.exp
        (T * θ ^ 2 * (∫ x, (f x) ^ 2 ∂μ) / (2 * (1 - θ * δ / 3)) - θ * u)) := by
  have hbf : ∀ x, |θ * f x| ≤ θ * δ := by
    intro x
    rw [abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (hb x) hθ.le
  have h := (compound_maximal_exp hN hm (hf.const_mul θ) hbf hT (θ * u)).2
  simp_rw [compound_mul hf, mul_lt_mul_iff_right₀ hθ] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hc := cumulant_bernstein (μ := μ) (hf.const_mul θ)
    (mul_nonneg hθ.le hδ) hθδ hbf
  have he : (∫ x, (θ * f x) ^ 2 ∂μ) = θ ^ 2 * ∫ x, (f x) ^ 2 ∂μ := by
    simp_rw [mul_pow]
    exact integral_const_mul _ _
  rw [he] at hc
  have hmul := mul_le_mul_of_nonneg_left hc T.coe_nonneg
  simpa only [mul_div_assoc, mul_assoc] using sub_le_sub_right hmul (θ * u)

end CriticalFK.P31
