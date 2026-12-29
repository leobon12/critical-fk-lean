import CriticalFK.P619AreaUp

/-! P619: negative moments from a Gaussian tail of an error in the exponent. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619

theorem gauss_sum {a : ℝ} (ha : 0 < a) (C k : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-a * (n : ℝ) ^ 2)) * ENNReal.ofReal (Real.exp (k * (n + 1))) < ⊤ := by
  have hs : Summable fun n : ℕ => max C 0 * Real.exp (k + (k + 1) ^ 2 / (4 * a)) * Real.exp (-1) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (hs.tsum_ofReal_lt_top)
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc C * Real.exp (-a * (n : ℝ) ^ 2) * Real.exp (k * (n + 1)) ≤ max C 0 * Real.exp (-a * (n : ℝ) ^ 2) * Real.exp (k * (n + 1)) := by
        gcongr; exact le_max_left _ _
    _ = max C 0 * Real.exp (-a * (n : ℝ) ^ 2 + k * (n + 1)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ max C 0 * Real.exp (k + (k + 1) ^ 2 / (4 * a) + n * (-1)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)
        have h : (k + 1) * n ≤ a * (n : ℝ) ^ 2 + (k + 1) ^ 2 / (4 * a) := by
          have h1 : 0 ≤ (2 * a * n - (k + 1)) ^ 2 / (4 * a) := by positivity
          have h2 : (2 * a * n - (k + 1)) ^ 2 / (4 * a) = a * (n : ℝ) ^ 2 - (k + 1) * n + (k + 1) ^ 2 / (4 * a) := by
            field_simp; ring
          linarith
        have h5 : (k + 1) * (n : ℝ) = k * n + n := by ring
        have h6 : -a * (n : ℝ) ^ 2 = -(a * (n : ℝ) ^ 2) := by ring
        have h7 : k * ((n : ℝ) + 1) = k * n + k := by ring
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, mul_assoc]

/-- Negative moments with a Gaussian error in the exponent. -/
theorem neg_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {E : ℝ → Set Ω} {C a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hE : ∀ A : ℝ, 0 ≤ A → P (E A) ≤ ENNReal.ofReal (C * Real.exp (-a * A ^ 2)))
    (h : ∀ᵐ ω ∂P, ∀ A : ℝ, ω ∉ E A → ENNReal.ofReal (Real.exp (-(2 * A))) * Y ω ≤ X ω)
    (hm : ∫⁻ ω, Y ω ^ (-(2 * q)) ∂P < ⊤) : ∫⁻ ω, X ω ^ (-q) ∂P < ⊤ := by
  let T : ℕ → Set Ω := fun n => toMeasurable P (E n)
  have hT : ∀ n, MeasurableSet (T n) := fun n => measurableSet_toMeasurable _ _
  let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (4 * q * (n + 1)))
  have key : ∀ᵐ ω ∂P, X ω ^ (-q) ≤ Y ω ^ (-(2 * q)) + (1 + ∑' n, (T n).indicator (fun _ => c n) ω) := by
    filter_upwards [h] with ω hω
    have hstep : ∀ n : ℕ, ω ∉ E n → X ω ^ (-q) ≤ Y ω ^ (-(2 * q)) + ENNReal.ofReal (Real.exp (4 * q * n)) := by
      intro n hn
      have h1 := hω n hn
      calc X ω ^ (-q) ≤ (ENNReal.ofReal (Real.exp (-(2 * n))) * Y ω) ^ (-q) := by
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg]; exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hq.le)
        _ = ((Y ω)⁻¹ * ENNReal.ofReal (Real.exp (2 * n))) ^ q := by
            have e0 : ENNReal.ofReal (Real.exp (-(2 * n))) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ENNReal.mul_inv (Or.inl e0) (Or.inl ENNReal.ofReal_ne_top),
              ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg, mul_comm]
        _ ≤ _ := by
            refine (mul_rpow_split _ _ hq.le).trans (le_of_eq ?_)
            rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
            congr 3
            · rw [show 2 * (n : ℝ) * (2 * q) = 4 * q * n by ring]
    by_cases hex : ∃ n : ℕ, ω ∉ E n
    · have h2 := hstep _ (Nat.find_spec hex)
      refine h2.trans (add_le_add_right ?_ _)
      rcases hk : Nat.find hex with _ | k
      · simp
      · have h3 : ω ∈ E k := by
          by_contra hc; exact absurd (Nat.find_min' hex hc) (by omega)
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (ENNReal.le_tsum k)
        rw [indicator_of_mem (subset_toMeasurable _ _ h3)]
        push_cast; exact le_rfl
    · push Not at hex
      have h4 : ∑' n, (T n).indicator (fun _ => c n) ω = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [indicator_of_mem (subset_toMeasurable _ _ (hex n))]
        exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
      rw [h4]; simp
  refine lt_of_le_of_lt (lintegral_mono_ae key) ?_
  rw [lintegral_add_left (hY.pow_const _), lintegral_add_left measurable_const,
    lintegral_tsum fun n => (measurable_const.indicator (hT n)).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨hm, ENNReal.add_lt_top.2 ⟨by simp, lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (gauss_sum ha C (4 * q))⟩⟩
  rw [lintegral_indicator_const (hT n), measure_toMeasurable, mul_comm]
  gcongr; exact hE n (Nat.cast_nonneg n)

end CriticalFK.P619
