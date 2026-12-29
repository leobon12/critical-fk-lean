import CriticalFK.P25Gauss
import CriticalFK.P1131

/-! P1187: weighted moments of the difference of two nested conditional means,
when the two laws are known on events only and the two variables agree there.
The estimates are the ones of P25Gauss, for two variables. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace CriticalFK.P1187
open InteractingSLE InteractingSLE.LocalSets
open P25 (CondGauss)

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X X₂ m₀ m₂ V₀ V₂ : Ω → ℝ} {E : Set Ω}

theorem wexp (hX : Measurable X) (hX2 : Measurable X₂) (h₂ : CondGauss 𝒢 P X₂ m₂ V₂)
    (h₀ : CondGauss 𝒥 P X m₀ V₀)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) (hE : MeasurableSet[𝒥] E)
    (hag : ∀ᵐ ω ∂P, ω ∈ E → X ω = X₂ ω) (l : ℝ) :
    ∫⁻ ω, W ω * E.indicator (fun ω =>
        ENNReal.ofReal (Real.exp (l * (m₀ ω - m₂ ω) - l ^ 2 * (V₂ ω - V₀ ω) / 2))) ω ∂P ≤
      ∫⁻ ω, W ω ∂P := by
  have hm2 : Measurable[𝒥] m₂ := h₂.meanM.mono h𝒢 le_rfl
  have hV2 : Measurable[𝒥] V₂ := h₂.varM.mono h𝒢 le_rfl
  have hY₀ : Measurable fun ω => X ω - m₀ ω := hX.sub (h₀.meanM.mono h₀.le le_rfl)
  have hY₂ : Measurable fun ω => X₂ ω - m₂ ω := hX2.sub (h₂.meanM.mono h₂.le le_rfl)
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
    _ ≤ ∫⁻ ω, (W * a) ω * ENNReal.ofReal (Real.exp (l * (X₂ ω - m₂ ω))) ∂P := by
        refine lintegral_mono_ae (hag.mono fun ω hω => ?_)
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h, he₁, Pi.mul_apply]
          rw [mul_assoc, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add]
          rw [hω h]; apply le_of_eq; congr 4; ring
        · simp [indicator_of_notMem h]
    _ = _ := s₂
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        simp only [Pi.mul_apply, ha]
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp

/-- Both signs together, on an event where the variances differ by at most `M`. -/
theorem wexp_abs (hX : Measurable X) (hX2 : Measurable X₂) (h₂ : CondGauss 𝒢 P X₂ m₂ V₂)
    (h₀ : CondGauss 𝒥 P X m₀ V₀) (hag : ∀ᵐ ω ∂P, ω ∈ E → X ω = X₂ ω)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) (hE : MeasurableSet[𝒥] E)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, ω ∈ E → V₂ ω - V₀ ω ≤ M) (l : ℝ) :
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
        refine lintegral_mono_ae (hM.mono fun ω hM => ?_)
        by_cases h : ω ∈ E
        · simp only [indicator_of_mem h]
          rw [← mul_add, mul_left_comm]
          gcongr
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_add, ← Real.exp_add, ← Real.exp_add]
          have h1 : l ^ 2 * (V₂ ω - V₀ ω) ≤ l ^ 2 * M :=
            mul_le_mul_of_nonneg_left (hM h) (sq_nonneg l)
          rcases abs_cases (m₀ ω - m₂ ω) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
          · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
            linarith
          · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
            linarith [neg_sq l]
        · simp [indicator_of_notMem h]
    _ ≤ c * (∫⁻ ω, W ω ∂P + ∫⁻ ω, W ω ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm l)]
        exact mul_le_mul_right (add_le_add (wexp hX hX2 h₂ h₀ h𝒢 hW hE hag l)
          (wexp hX hX2 h₂ h₀ h𝒢 hW hE hag (-l))) c
    _ = _ := by
        rw [← two_mul, ← mul_assoc, mul_comm c, hc, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]

/-- The first absolute moment of the difference is small where the variances are close. -/
theorem w_abs (hX : Measurable X) (hX2 : Measurable X₂) (h₂ : CondGauss 𝒢 P X₂ m₂ V₂)
    (h₀ : CondGauss 𝒥 P X m₀ V₀) (hag : ∀ᵐ ω ∂P, ω ∈ E → X ω = X₂ ω)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) (hE : MeasurableSet[𝒥] E)
    {η : ℝ} (hη : 0 < η) (hM : ∀ᵐ ω ∂P, ω ∈ E → V₂ ω - V₀ ω ≤ η ^ 2) :
    ∫⁻ ω, W ω * E.indicator (fun ω => ENNReal.ofReal |m₀ ω - m₂ ω|) ω ∂P ≤
      ENNReal.ofReal (4 * η) * ∫⁻ ω, W ω ∂P := by
  have h := wexp_abs hX hX2 h₂ h₀ hag h𝒢 hW hE hM η⁻¹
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
theorem w_sq (hX : Measurable X) (hX2 : Measurable X₂) (h₂ : CondGauss 𝒢 P X₂ m₂ V₂)
    (h₀ : CondGauss 𝒥 P X m₀ V₀) (hag : ∀ᵐ ω ∂P, ω ∈ E → X ω = X₂ ω)
    (h𝒢 : 𝒢 ≤ 𝒥) {W : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) (hE : MeasurableSet[𝒥] E)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, ω ∈ E → V₂ ω - V₀ ω ≤ M) :
    ∫⁻ ω, W ω * E.indicator (fun ω => ENNReal.ofReal ((m₀ ω - m₂ ω) ^ 2)) ω ∂P ≤
      ENNReal.ofReal (4 * Real.exp (M / 2)) * ∫⁻ ω, W ω ∂P := by
  have h := wexp_abs hX hX2 h₂ h₀ hag h𝒢 hW hE hM 1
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

open IGBlueprint in
/-- A scalar Gaussian law on a recorded event, as a global conditional law. -/
theorem condGauss_of_scalar (h𝒢 : 𝒢 ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[𝒢] A)
    {m v : Ω → ℝ} (hX : Measurable X) (hm : Measurable[𝒢] m) (hv : Measurable[𝒢] v)
    (h0 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ v ω) (h : P1074.ScalarLawOn 𝒢 P A X m v) :
    CondGauss 𝒢 P (A.indicator X) (A.indicator m) (A.indicator fun ω => max (v ω) 0) := by
  have hcm : Measurable cis := by unfold cis; fun_prop
  have hn : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by rw [cis, Complex.norm_exp_ofReal_mul_I]
  refine ⟨h𝒢, hm.indicator hA, (hv.max measurable_const).indicator hA, fun ω => ?_, fun t => ?_⟩
  · by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]; exact le_max_right _ _
    · simp only [indicator_of_notMem hω]; exact le_rfl
  set f : Ω → ℂ := A.indicator fun ω => cis (t * X ω) with hf
  have hfm : Measurable f := (hcm.comp (hX.const_mul t)).indicator (h𝒢 _ hA)
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => (norm_indicator_le_norm_self _ _).trans (hn _).le)
  set q : Ω → ℂ := A.indicator fun ω => charGaussian (t * m ω) (t ^ 2 * v ω) with hq
  have hqm : Measurable[𝒢] q := by
    refine Measurable.indicator ?_ hA
    exact @Lib.N30_4Fin.measurable_charGaussian Ω 𝒢 _ _ (hm.const_mul t) (hv.const_mul _)
  have hqi : Integrable q P := by
    refine Integrable.of_bound (hqm.mono h𝒢 le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [h0] with ω h0
    by_cases hω : ω ∈ A
    · rw [hq, indicator_of_mem hω]
      exact P202.norm_charGaussian_le _ (mul_nonneg (sq_nonneg t) (h0 hω))
    · rw [hq, indicator_of_notMem hω]; simp
  have h1 : q =ᵐ[P] P[f | 𝒢] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hfi (fun s _ _ => hqi.integrableOn)
      (fun s hs _ => ?_) hqm.stronglyMeasurable.aestronglyMeasurable
    rw [hq, hf, setIntegral_indicator (h𝒢 _ hA), setIntegral_indicator (h𝒢 _ hA)]
    exact (h _ (hs.inter hA) inter_subset_right t).symm
  set r : Ω → ℂ := fun ω => cis (-(t * A.indicator m ω)) with hr
  have hrm : Measurable[𝒢] r := hcm.comp ((hm.indicator hA).const_mul t).neg
  set j : Ω → ℂ := Aᶜ.indicator fun _ => 1 with hj
  have hjm : Measurable[𝒢] j := measurable_const.indicator hA.compl
  have hji : Integrable j P := (integrable_const 1).indicator (h𝒢 _ hA.compl)
  have hrf : Integrable (fun ω => r ω * f ω) P :=
    hfi.bdd_mul (hrm.mono h𝒢 le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => (hn _).le)
  have h2 := condExp_bilin_of_stronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ) (μ := P)
    hrm.stronglyMeasurable hrf hfi
  have h3 := condExp_add hrf hji 𝒢
  have h4 : P[j | 𝒢] = j := condExp_of_stronglyMeasurable h𝒢 hjm.stronglyMeasurable hji
  have e : (fun ω => Complex.exp (Complex.I * ((t * (A.indicator X ω - A.indicator m ω) : ℝ) : ℂ))) =
      (fun ω => r ω * f ω) + j := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [hr, hf, hj, Pi.add_apply, indicator_of_mem hω,
        indicator_of_notMem (notMem_compl_iff.2 hω), add_zero, cis]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    · simp only [hr, hf, hj, Pi.add_apply, indicator_of_notMem hω,
        indicator_of_mem (mem_compl hω)]
      simp
  rw [e]
  filter_upwards [h0, h1, h2, h3] with ω h0 h1 h2 h3
  rw [h3, Pi.add_apply, h4]
  have h2' : (P[fun ω => r ω * f ω | 𝒢]) ω = r ω * (P[f | 𝒢]) ω := h2
  rw [h2', ← h1]
  by_cases hω : ω ∈ A
  · simp only [hr, hq, hj, indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.2 hω),
      add_zero, cis, charGaussian, max_eq_left (h0 hω)]
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  · simp only [hr, hq, hj, indicator_of_notMem hω, indicator_of_mem (mem_compl hω)]
    simp

end CriticalFK.P1187
