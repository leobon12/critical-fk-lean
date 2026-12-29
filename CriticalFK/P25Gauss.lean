import InteractingSLE.GFF.LocalSets.Prop38Moment

/-! P25: two nested conditional Gaussian laws of one variable: weighted exponential moments of the
difference of the two means. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace CriticalFK.P25
open InteractingSLE InteractingSLE.LocalSets

/-- Given `𝒢` the variable `X` is Gaussian with mean `m` and variance `V`. -/
structure CondGauss {Ω : Type*} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X m V : Ω → ℝ) : Prop where
  le : 𝒢 ≤ mΩ
  meanM : Measurable[𝒢] m
  varM : Measurable[𝒢] V
  var0 : ∀ ω, 0 ≤ V ω
  char : ∀ t : ℝ, P[fun ω => Complex.exp (Complex.I * ((t * (X ω - m ω) : ℝ) : ℂ)) | 𝒢] =ᵐ[P]
    fun ω => ((Real.exp (-(1 / 2) * (t ^ 2 * V ω)) : ℝ) : ℂ)

variable {Ω : Type*} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X m₀ m₂ V₀ V₂ : Ω → ℝ}

theorem wexp (hX : Measurable X) (h₂ : CondGauss 𝒢 P X m₂ V₂) (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) {E : Set Ω} (hE : MeasurableSet[𝒥] E)
    (l : ℝ) :
    ∫⁻ ω, W ω * E.indicator (fun ω =>
        ENNReal.ofReal (Real.exp (l * (m₀ ω - m₂ ω) - l ^ 2 * (V₂ ω - V₀ ω) / 2))) ω ∂P ≤
      ∫⁻ ω, W ω ∂P := by
  have hm2 : Measurable[𝒥] m₂ := h₂.meanM.mono h𝒢 le_rfl
  have hV2 : Measurable[𝒥] V₂ := h₂.varM.mono h𝒢 le_rfl
  have hY₀ : Measurable fun ω => X ω - m₀ ω := hX.sub (h₀.meanM.mono h₀.le le_rfl)
  have hY₂ : Measurable fun ω => X ω - m₂ ω := hX.sub (h₂.meanM.mono h₂.le le_rfl)
  set a : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(l ^ 2 * V₂ ω / 2))) with ha
  have ham : Measurable[𝒢] a := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((measurable_const.mul h₂.varM).div_const _).neg)
  set e₁ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (l * (m₀ ω - m₂ ω))) with he₁
  have he₁m : Measurable[𝒥] e₁ := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (h₀.meanM.sub hm2)))
  have hW₀ : Measurable[𝒥] fun ω => W ω * E.indicator (fun ω => a ω * e₁ ω) ω :=
    (hW.mono h𝒢 le_rfl).mul (((ham.mono h𝒢 le_rfl).mul he₁m).indicator hE)
  have s₀ := lintegral_mul_exp_of_condCharFun h₀.le hY₀ (h₀.varM.mono h₀.le le_rfl)
    (Eventually.of_forall h₀.var0) h₀.char hW₀ l
  have s₂ := lintegral_mul_exp_of_condCharFun h₂.le hY₂ (h₂.varM.mono h₂.le le_rfl)
    (Eventually.of_forall h₂.var0) h₂.char (hW.mul ham) l
  calc _ = ∫⁻ ω, W ω * E.indicator (fun ω => a ω * e₁ ω) ω *
        ENNReal.ofReal (Real.exp (l ^ 2 * V₀ ω / 2)) ∂P := by
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h, ha, he₁]
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3; ring
        · simp [indicator_of_notMem h]
    _ = _ := s₀.symm
    _ ≤ ∫⁻ ω, (W * a) ω * ENNReal.ofReal (Real.exp (l * (X ω - m₂ ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h, he₁, Pi.mul_apply]
          rw [mul_assoc, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add]
          apply le_of_eq; congr 4; ring
        · simp [indicator_of_notMem h]
    _ = _ := s₂
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        simp only [Pi.mul_apply, ha]
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp

/-- Both signs together, on an event where the variances differ by at most `M`. -/
theorem wexp_abs (hX : Measurable X) (h₂ : CondGauss 𝒢 P X m₂ V₂) (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) {E : Set Ω} (hE : MeasurableSet[𝒥] E)
    {M : ℝ} (hM : ∀ ω ∈ E, V₂ ω - V₀ ω ≤ M) (l : ℝ) :
    ∫⁻ ω, W ω * E.indicator (fun ω => ENNReal.ofReal (Real.exp (l * |m₀ ω - m₂ ω|))) ω ∂P ≤
      ENNReal.ofReal (2 * Real.exp (l ^ 2 * M / 2)) * ∫⁻ ω, W ω ∂P := by
  have hm : ∀ s : ℝ, Measurable fun ω => W ω * E.indicator (fun ω =>
      ENNReal.ofReal (Real.exp (s * (m₀ ω - m₂ ω) - s ^ 2 * (V₂ ω - V₀ ω) / 2))) ω := fun s => by
    have h1 := h₀.meanM.mono h₀.le le_rfl
    have h2 := h₂.meanM.mono h₂.le le_rfl
    have h3 := h₀.varM.mono h₀.le le_rfl
    have h4 := h₂.varM.mono h₂.le le_rfl
    exact (hW.mono h₂.le le_rfl).mul (Measurable.indicator (by fun_prop) (h₀.le _ hE))
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l ^ 2 * M / 2)) with hc
  calc _ ≤ ∫⁻ ω, c * ((W ω * E.indicator (fun ω => ENNReal.ofReal
          (Real.exp (l * (m₀ ω - m₂ ω) - l ^ 2 * (V₂ ω - V₀ ω) / 2))) ω) +
        W ω * E.indicator (fun ω => ENNReal.ofReal
          (Real.exp ((-l) * (m₀ ω - m₂ ω) - (-l) ^ 2 * (V₂ ω - V₀ ω) / 2))) ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h]
          rw [← mul_add, mul_left_comm]
          gcongr
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_add, ← Real.exp_add, ← Real.exp_add]
          have h1 : l ^ 2 * (V₂ ω - V₀ ω) ≤ l ^ 2 * M :=
            mul_le_mul_of_nonneg_left (hM ω h) (sq_nonneg l)
          rcases abs_cases (m₀ ω - m₂ ω) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
          · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
            linarith
          · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
            linarith [neg_sq l]
        · simp [indicator_of_notMem h]
    _ ≤ c * (∫⁻ ω, W ω ∂P + ∫⁻ ω, W ω ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm l)]
        exact mul_le_mul_right (add_le_add (wexp hX h₂ h₀ h𝒢 hW hE l)
          (wexp hX h₂ h₀ h𝒢 hW hE (-l))) c
    _ = _ := by
        rw [← two_mul, ← mul_assoc, mul_comm c, hc, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]

/-- The first absolute moment of the difference is small where the variances are close. -/
theorem w_abs (hX : Measurable X) (h₂ : CondGauss 𝒢 P X m₂ V₂) (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) {E : Set Ω} (hE : MeasurableSet[𝒥] E)
    {η : ℝ} (hη : 0 < η) (hM : ∀ ω ∈ E, V₂ ω - V₀ ω ≤ η ^ 2) :
    ∫⁻ ω, W ω * E.indicator (fun ω => ENNReal.ofReal |m₀ ω - m₂ ω|) ω ∂P ≤
      ENNReal.ofReal (4 * η) * ∫⁻ ω, W ω ∂P := by
  have h := wexp_abs hX h₂ h₀ h𝒢 hW hE hM η⁻¹
  have e : (η⁻¹) ^ 2 * η ^ 2 / 2 = 1 / 2 := by field_simp
  rw [e] at h
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal η *
        (W ω * E.indicator (fun ω => ENNReal.ofReal (Real.exp (η⁻¹ * |m₀ ω - m₂ ω|))) ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h]
          rw [mul_left_comm, ← ENNReal.ofReal_mul hη.le]
          gcongr
          have h3 := Real.add_one_le_exp (η⁻¹ * |m₀ ω - m₂ ω|)
          calc |m₀ ω - m₂ ω| = η * (η⁻¹ * |m₀ ω - m₂ ω|) := by field_simp
            _ ≤ _ := by gcongr; linarith
        · simp [indicator_of_notMem h]
    _ ≤ ENNReal.ofReal η * (ENNReal.ofReal (2 * Real.exp (1 / 2)) * ∫⁻ ω, W ω ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hη.le]
        have h5 : η * (2 * Real.exp (1 / 2)) ≤ 4 * η := by nlinarith
        gcongr ENNReal.ofReal ?_ * _

/-- The second moment of the difference is bounded where the variances differ by a bounded
amount. -/
theorem w_sq (hX : Measurable X) (h₂ : CondGauss 𝒢 P X m₂ V₂) (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) {E : Set Ω} (hE : MeasurableSet[𝒥] E)
    {M : ℝ} (hM : ∀ ω ∈ E, V₂ ω - V₀ ω ≤ M) :
    ∫⁻ ω, W ω * E.indicator (fun ω => ENNReal.ofReal ((m₀ ω - m₂ ω) ^ 2)) ω ∂P ≤
      ENNReal.ofReal (4 * Real.exp (M / 2)) * ∫⁻ ω, W ω ∂P := by
  have h := wexp_abs hX h₂ h₀ h𝒢 hW hE hM 1
  simp only [one_pow, one_mul] at h
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal 2 *
        (W ω * E.indicator (fun ω => ENNReal.ofReal (Real.exp |m₀ ω - m₂ ω|)) ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h]
          rw [mul_left_comm, ← ENNReal.ofReal_mul zero_le_two]
          gcongr
          have h3 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (m₀ ω - m₂ ω))
          rw [sq_abs] at h3
          have h4 := abs_nonneg (m₀ ω - m₂ ω)
          linarith
        · simp [indicator_of_notMem h]
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (2 * Real.exp (M / 2)) * ∫⁻ ω, W ω ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]; congr 2; ring

end CriticalFK.P25
