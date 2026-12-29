import CriticalFK.P201Hyp

/-! P201: length and area: above every boundary interval there is a vertical segment with a short image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P201
open CriticalFK.P25

variable {F : ℂ → ℂ}

/-- The image of a vertical segment down to the boundary. -/
theorem vert_len (hd : DifferentiableOn ℂ F H) {u Y : ℝ} (hY : 0 < Y)
    (hc : ContinuousWithinAt F (insert (u : ℂ) H) u) :
    ‖F (u + Y * Complex.I) - F u‖ₑ ≤ ∫⁻ v in Ioo 0 Y, ‖deriv F (u + v * Complex.I)‖ₑ := by
  have hdc : ContinuousOn (deriv F) H := (hd.deriv QuantumZipper.isOpen_H).continuousOn
  have hd1 : ∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => F (u + y * Complex.I))
      (deriv F (u + y * Complex.I) * Complex.I) y := fun y hy => by
    have h1 : HasDerivAt F (deriv F (u + y * Complex.I)) (u + y * Complex.I) :=
      (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (vert_mem u hy))).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => (u + y * Complex.I : ℂ)) Complex.I y := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (u : ℂ)
      simpa using this
    exact h1.comp y h2
  have key : ∀ ε ∈ Ioo 0 Y, ‖F (u + Y * Complex.I) - F (u + ε * Complex.I)‖ₑ ≤
      ∫⁻ v in Ioo 0 Y, ‖deriv F (u + v * Complex.I)‖ₑ := fun ε hε => by
    have hcv : ContinuousOn (fun y : ℝ => deriv F (u + y * Complex.I) * Complex.I) (uIcc ε Y) := by
      refine ContinuousOn.mul (hdc.comp (by fun_prop) fun y hy => ?_) continuousOn_const
      rw [uIcc_of_le hε.2.le] at hy
      exact vert_mem u (hε.1.trans_le hy.1)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => F (u + y * Complex.I))
      (fun y hy => hd1 y (hε.1.trans_le (by rw [uIcc_of_le hε.2.le] at hy; exact hy.1))) hcv.intervalIntegrable
    have hft' : F (u + Y * Complex.I) - F (u + ε * Complex.I) = _ := hft.symm
    rw [hft', intervalIntegral.integral_of_le hε.2.le]
    · refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← restrict_Ioo_eq_restrict_Ioc]
      refine (lintegral_mono_set (Ioo_subset_Ioo_left hε.1.le)).trans (le_of_eq ?_)
      refine lintegral_congr fun v => ?_
      rw [enorm_mul, show ‖Complex.I‖ₑ = 1 by simp [enorm_eq_nnnorm], mul_one]
  have hlim : Tendsto (fun ε : ℝ => ‖F (u + Y * Complex.I) - F (u + ε * Complex.I)‖ₑ) (𝓝[Ioo 0 Y] 0)
      (𝓝 ‖F (u + Y * Complex.I) - F u‖ₑ) := by
    have h1 : Tendsto (fun ε : ℝ => (u + ε * Complex.I : ℂ)) (𝓝[Ioo 0 Y] 0) (𝓝[insert (u : ℂ) H] (u : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun ε : ℝ => (u + ε * Complex.I : ℂ)) (𝓝 0) (𝓝 (u + (0 : ℝ) * Complex.I)) :=
          Continuous.tendsto (by fun_prop) _
        rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε using Or.inr (vert_mem u hε.1)
    exact (continuous_enorm.tendsto _).comp (tendsto_const_nhds.sub (hc.tendsto.comp h1))
  have hne : (𝓝[Ioo 0 Y] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hY.ne]; exact left_mem_Icc.2 hY.le
  exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- **Length and area.** -/
theorem len_area (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {a : ℝ} (ha : 0 < a)
    (hA : volume (F '' H) ≤ ENNReal.ofReal (a ^ 2)) (c : ℝ) {Y : ℝ} (hY : 0 < Y)
    (hc : ∀ u ∈ Ioo (c - Y / 2) (c + Y / 2), ContinuousWithinAt F (insert (u : ℂ) H) u) :
    ∃ u ∈ Ioo (c - Y / 2) (c + Y / 2), ‖F (u + Y * Complex.I) - F u‖ ≤ 2 * a := by
  by_contra hcon
  push Not at hcon
  set J := Ioo (c - Y / 2) (c + Y / 2) with hJ
  have hm : Measurable fun z : ℂ => ‖deriv F z‖ₑ := (measurable_deriv F).enorm
  have hmp : Measurable fun p : ℝ × ℝ => ‖deriv F (p.1 + p.2 * Complex.I)‖ₑ := hm.comp (by fun_prop)
  -- the integral over the box
  have h1 : ENNReal.ofReal (2 * a) * ENNReal.ofReal Y ≤
      ∫⁻ p in J ×ˢ Ioo 0 Y, ‖deriv F (p.1 + p.2 * Complex.I)‖ₑ ∂(volume : Measure ℝ).prod volume := by
    rw [setLIntegral_prod _ hmp.aemeasurable]
    calc _ = ∫⁻ _ in J, ENNReal.ofReal (2 * a) := by
          rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun u hu => by
          refine le_trans ?_ (vert_len hd hY (hc u hu))
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hcon u hu).le
  have h2 : ∫⁻ p in J ×ˢ Ioo 0 Y, ‖deriv F (p.1 + p.2 * Complex.I)‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume ≤
      ENNReal.ofReal (a ^ 2) := by
    refine le_trans ?_ hA
    rw [show volume (F '' H) = _ from
      QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv QuantumZipper.isOpen_H hd hi]
    set S : Set ℂ := J ×ℂ Ioo 0 Y with hS
    have hSm : MeasurableSet S := (Complex.measurable_re measurableSet_Ioo).inter (Complex.measurable_im measurableSet_Ioo)
    have hSH : S ⊆ H := fun z hz => hz.2.1
    have e := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage hSm (hm.pow_const 2)
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hSH)
    refine Eq.trans ?_ e
    refine setLIntegral_congr_fun_ae (measurableSet_Ioo.prod measurableSet_Ioo) (ae_of_all _ fun p _ => ?_)
    rw [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  have h3 : ∀ x : ℝ≥0∞, x ≠ ∞ → x ≤ ENNReal.ofReal (Y / (2 * a)) * x ^ 2 + ENNReal.ofReal (a / (2 * Y)) := by
    intro x hx
    lift x to NNReal using hx
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow x.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Y / (2 * a) * (x : ℝ) ^ 2 + a / (2 * Y) - x = (Y * x - a) ^ 2 / (2 * a * Y) := by field_simp; ring
    have h4 : 0 ≤ (Y * x - a) ^ 2 / (2 * a * Y) := by positivity
    linarith
  have h5 : ENNReal.ofReal (2 * a) * ENNReal.ofReal Y ≤ ENNReal.ofReal (Y / (2 * a)) * ENNReal.ofReal (a ^ 2) +
      ENNReal.ofReal (a / (2 * Y)) * (ENNReal.ofReal Y * ENNReal.ofReal Y) := by
    refine h1.trans ((lintegral_mono fun p => h3 _ enorm_ne_top).trans ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hmp.pow_const 2), setLIntegral_const,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, show c + Y / 2 - (c - Y / 2) = Y by ring, sub_zero]
    exact add_le_add (mul_le_mul' le_rfl h2) le_rfl
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have : Y / (2 * a) * a ^ 2 + a / (2 * Y) * (Y * Y) = a * Y := by field_simp; ring
  rw [this] at h5
  nlinarith [mul_pos ha hY]

end CriticalFK.P201
