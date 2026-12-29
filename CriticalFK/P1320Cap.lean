import CriticalFK.P1320Topo
import IGBlueprint.Lib.N74_1Area
import LQGMetric.Field.Green

/-! P1320: the energy of a function which takes the values 0 and 1 on every circle of an annulus. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real
open IGBlueprint.Lib.N74_1Area
namespace CriticalFK.P1320

theorem exists_angle {c z : ℂ} {r : ℝ} (h : ‖z - c‖ = r) : ∃ θ ∈ Icc (-π) π, pz c r θ = z := by
  refine ⟨Complex.arg (z - c), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  have := Complex.norm_mul_cos_add_sin_mul_I (z - c)
  rw [h] at this
  unfold pz
  push_cast
  rw [this]; ring

/-- The oscillation on a circle is at most the length of the image. -/
theorem osc_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (ζ : ℂ) {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b)
    (h : Icc a b ⊆ Icc (-π) π) :
    ‖f (pz ζ r b) - f (pz ζ r a)‖ₑ ≤ ell (fun z => ‖fderiv ℝ f z‖ₑ) ζ r := by
  set g : ℝ → ℝ := fun θ => f (pz ζ r θ) with hg
  have hcd : ContDiff ℝ 1 g := hf.comp (contDiff_pz ζ r)
  have hd : ∀ θ ∈ Icc a b, ‖deriv g θ‖ₑ ≤ ‖fderiv ℝ f (pz ζ r θ)‖ₑ * ENNReal.ofReal r := by
    intro θ _
    have h1 := ((hf.differentiable (by simp) (pz ζ r θ)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_pz ζ r θ)).deriv
    rw [show g = f ∘ pz ζ r from rfl, h1]
    refine (ContinuousLinearMap.le_opENorm _ _).trans (le_of_eq ?_)
    congr 1
    rw [← ofReal_norm, norm_deriv_pz, abs_of_nonneg hr]
  calc ‖g b - g a‖ₑ ≤ ∫⁻ θ in Icc a b, ‖deriv g θ‖ₑ :=
        enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd.contDiffOn hab
    _ ≤ ∫⁻ θ in Icc a b, ‖fderiv ℝ f (pz ζ r θ)‖ₑ * ENNReal.ofReal r :=
        setLIntegral_mono' measurableSet_Icc hd
    _ ≤ ∫⁻ θ in Icc (-π) π, ‖fderiv ℝ f (pz ζ r θ)‖ₑ * ENNReal.ofReal r := lintegral_mono_set h
    _ = _ := by rw [ell, setLIntegral_congr Ioo_ae_eq_Icc.symm]

/-- **Capacity of an annulus.** -/
theorem log_le_energy {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (h : ∀ r ∈ Ioo a b, (∃ z, ‖z - c‖ = r ∧ f z = 0) ∧ ∃ z, ‖z - c‖ = r ∧ f z = 1) :
    Real.log (b / a) ≤ (2 * π) ^ 2 * LQGMetric.gradEnergy f := by
  have hdc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨r, hr, hle⟩ := exists_good_radius (g := fun z => ‖fderiv ℝ f z‖ₑ)
    hdc.enorm.measurable c ha hab
  obtain ⟨⟨z, hz, hz0⟩, w, hw, hw1⟩ := h r hr
  have h1 : 1 ≤ ell (fun z => ‖fderiv ℝ f z‖ₑ) c r := by
    obtain ⟨θ, hθ, rfl⟩ := exists_angle hz
    obtain ⟨φ, hφ, rfl⟩ := exists_angle hw
    have hr0 : 0 ≤ r := (ha.trans hr.1).le
    rcases le_total θ φ with h | h
    · have := osc_le hf c hr0 h (Icc_subset_Icc hθ.1 hφ.2)
      rw [hz0, hw1] at this
      simpa using this
    · have := osc_le hf c hr0 h (Icc_subset_Icc hφ.1 hθ.2)
      rw [hz0, hw1] at this
      simpa using this
  have hint : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    refine (hdc.norm.pow 2).integrable_of_hasCompactSupport ((hs.fderiv ℝ).mono' ?_)
    refine subset_trans (fun z hz => ?_) (subset_tsupport _)
    have hz : ‖fderiv ℝ f z‖ ^ 2 ≠ 0 := hz
    exact fun h0 => hz (by rw [h0, norm_zero]; norm_num)
  have h2 : ∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ 2 = ENNReal.ofReal (∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h2, ← ENNReal.ofReal_mul (by positivity)] at hle
  have h3 : ENNReal.ofReal (Real.log (b / a)) ≤ ENNReal.ofReal (2 * π * ∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
    refine le_trans ?_ hle
    calc ENNReal.ofReal (Real.log (b / a)) = 1 ^ 2 * ENNReal.ofReal (Real.log (b / a)) := by simp
      _ ≤ _ := by gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun z => by positivity))).1 h3
  refine h4.trans (le_of_eq ?_)
  unfold LQGMetric.gradEnergy
  field_simp

end CriticalFK.P1320
