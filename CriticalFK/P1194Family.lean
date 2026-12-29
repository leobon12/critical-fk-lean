import CriticalFK.P1168Modes

/-! P1194: one event of full measure for a countable family of tests in every
scale, when the variances decay geometrically in the scale. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Real ENNReal
namespace CriticalFK.P1194
open LQGMetric QuantumZipper

theorem uniform_family {W : Window} (hW : ZBAdmissible W) {c : ℂ → ℝ}
    (hcl : LocallyIntegrableOn c (points W)) {ι : Type} [Countable ι] (φ : ℕ → ι → Test W)
    (v : ι → ℝ) (hv : ∀ p, 0 < v p) (hs : Summable fun p => (v p ^ 2)⁻¹) {A : ℝ} (hA0 : 0 ≤ A)
    (hcov : ∀ᶠ k in atTop, ∀ p, zeroGFFTestCov W (φ k p) (φ k p) ≤ A * (1 / 2) ^ k) :
    ∀ᵐ h ∂gffLaw W c, ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ p, |h (φ k p) - ∫ z, c z * φ k p z| ≤ s k * v p := by
  obtain ⟨hP, -, hX⟩ := Lib.N25_2.gff_gffLaw hW hcl
  let X : ℕ → ι → Fld W → ℝ := fun k p h => h (φ k p) - ∫ z, c z * φ k p z
  have hXm (k p) : Measurable (X k p) := hX.measurable (φ k p)
  let w : ι → ℝ := fun p => (v p ^ 2)⁻¹
  have hw0 (p) : 0 < w p := by have := hv p; dsimp only [w]; positivity
  let F : ℕ → Fld W → ℝ≥0∞ := fun k h => ∑' p, ENNReal.ofReal (w p * X k p h ^ 2)
  have hFt (k p) : Measurable fun h => ENNReal.ofReal (w p * X k p h ^ 2) :=
    (((hXm k p).pow_const 2).const_mul _).ennreal_ofReal
  have hFm (k) : Measurable (F k) := Measurable.tsum fun p => hFt k p
  let C : ℝ≥0∞ := (∑' p, ENNReal.ofReal (w p)) * ENNReal.ofReal A
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (hs.tsum_ofReal_ne_top) ENNReal.ofReal_ne_top
  have hint : ∀ᶠ k in atTop, ∫⁻ h, F k h ∂gffLaw W c ≤ C * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    filter_upwards [hcov] with k hk
    have e : (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = ((2 : ℝ≥0∞)⁻¹) ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [lintegral_tsum fun p => (hFt k p).aemeasurable]
    calc _ ≤ ∑' p, ENNReal.ofReal (w p) * (ENNReal.ofReal A * ((2 : ℝ≥0∞)⁻¹) ^ k) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          set T := φ k p with hT
          have hm := hX.measurable T
          have hL : MemLp (X k p) 2 (gffLaw W c) :=
            (hX.gaussian.hasGaussianLaw_eval T).memLp_two
          have hv : ∫ h, X k p h ^ 2 ∂gffLaw W c = zeroGFFTestCov W T T := by
            have h1 := variance_of_integral_eq_zero hm.aemeasurable (hX.centered T)
            have h2 := covariance_self (μ := gffLaw W c) hm.aemeasurable
            exact h1.symm.trans (h2.symm.trans (hX.covariance_eq T T))
          rw [← ofReal_integral_eq_lintegral_ofReal (hL.integrable_sq.const_mul _)
            (Eventually.of_forall fun _ => mul_nonneg (hw0 p).le (sq_nonneg _)),
            integral_const_mul, hv, ENNReal.ofReal_mul (hw0 p).le, ← e, ← ENNReal.ofReal_mul hA0]
          gcongr
          exact hk p
      _ = _ := by rw [ENNReal.tsum_mul_right, mul_assoc]
  have hfin : ∀ᶠ k in atTop, ∀ᵐ h ∂gffLaw W c, F k h < ⊤ := by
    filter_upwards [hint] with k hk
    refine ae_lt_top (hFm k) (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ?_) hk)
    exact ENNReal.pow_ne_top (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfin
  have hfin' : ∀ᵐ h ∂gffLaw W c, ∀ k, N ≤ k → F k h < ⊤ :=
    ae_all_iff.2 fun k => by
      by_cases hk : N ≤ k
      · filter_upwards [hN k hk] with h hh _ using hh
      · exact Eventually.of_forall fun _ h => absurd h hk
  have hlim : ∀ᵐ h ∂gffLaw W c, Tendsto (fun k => √(F k h).toReal) atTop (𝓝 0) := by
    refine Lib.N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
      (fun k => (hFm k).ennreal_toReal.sqrt.aemeasurable) hC ?_
    filter_upwards [hint] with k hk
    refine (lintegral_mono fun h => ?_).trans hk
    dsimp only
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  filter_upwards [hfin', hlim] with h h1 h2
  refine ⟨_, h2, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk p
  have h3 : ENNReal.ofReal (w p * X k p h ^ 2) ≤ F k h :=
    ENNReal.le_tsum (f := fun p => ENNReal.ofReal (w p * X k p h ^ 2)) p
  have h4 := (ENNReal.ofReal_le_iff_le_toReal (h1 k hk).ne).1 h3
  have hvp := hv p
  have h5 : X k p h ^ 2 ≤ (F k h).toReal * v p ^ 2 := by
    have h6 : w p = (v p ^ 2)⁻¹ := rfl
    rwa [h6, inv_mul_le_iff₀ (by positivity), mul_comm] at h4
  change |X k p h| ≤ _
  rw [← Real.sqrt_sq hvp.le, ← Real.sqrt_mul ENNReal.toReal_nonneg]
  exact Real.abs_le_sqrt h5

end CriticalFK.P1194
