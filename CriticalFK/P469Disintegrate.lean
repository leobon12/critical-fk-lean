import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! Uniqueness of finite conditional laws under a sigma-finite mixture. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace CriticalFK.P469

/-- Finite kernels are determined almost everywhere by all joint tests.
The mixing measure may have infinite total mass. -/
theorem finite_kernel_eq_of_tests {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [SigmaFinite μ] (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : ∀ G : X × Y → ℝ≥0∞, Measurable G →
      ∫⁻ x, ∫⁻ y, G (x, y) ∂κ x ∂μ = ∫⁻ x, ∫⁻ y, G (x, y) ∂η x ∂μ) :
    κ =ᵐ[μ] η := by
  obtain ⟨g, hg0, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hgm' : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  let : IsFiniteMeasure (μ.withDensity fun x => (g x : ℝ≥0∞)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgi.trans ENNReal.one_lt_top⟩
  have he : ∀ (k : Kernel X Y) [IsFiniteKernel k] (s : Set (X × Y)), MeasurableSet s →
      ((μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ k) s =
        ∫⁻ x, ∫⁻ y, (g x : ℝ≥0∞) * s.indicator 1 (x, y) ∂k x ∂μ := by
    intro k _ s hs
    rw [Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hgm' (Kernel.measurable_kernel_prodMk_left (κ := k) hs)]
    refine lintegral_congr fun x => ?_
    have e : ∫⁻ y, s.indicator 1 (x, y) ∂k x = k x (Prod.mk x ⁻¹' s) := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, e]
    rfl
  have hc : (μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ κ =
      (μ.withDensity fun x => (g x : ℝ≥0∞)) ⊗ₘ η := by
    ext s hs
    rw [he κ s hs, he η s hs]
    exact h _ ((hgm'.comp measurable_fst).mul (measurable_one.indicator hs))
  exact (withDensity_absolutelyContinuous' hgm'.aemeasurable
    (ae_of_all _ fun x => ENNReal.coe_ne_zero.2 (hg0 x).ne')).ae_le
      (Kernel.ae_eq_of_compProd_eq hc)

/-- The constant in a proportional mixture of conditional probabilities is one.
This also identifies the conditional laws, with a single null set for all tests. -/
theorem kernel_eq_of_proportional_tests {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [SigmaFinite μ] [NeZero μ] (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η]
    (hη : ∀ x, η x univ ≤ 1)
    (hp : ∀ᵐ x ∂μ, κ x univ = 1 ∧ η x univ = 1)
    {k : ℝ≥0∞} (hk : k < ⊤)
    (h : ∀ G : X × Y → ℝ≥0∞, Measurable G →
      ∫⁻ x, ∫⁻ y, G (x, y) ∂κ x ∂μ =
        k * ∫⁻ x, ∫⁻ y, G (x, y) ∂η x ∂μ) :
    k = 1 ∧ κ =ᵐ[μ] η := by
  let η' : Kernel X Y := ⟨fun x => k • η x,
    Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact (η.measurable_coe hs).const_mul k⟩
  let : IsFiniteKernel η' := ⟨⟨k, hk, fun x => by
    change k * η x univ ≤ k
    calc k * η x univ ≤ k * 1 := by gcongr; exact hη x
         _ = k := mul_one k⟩⟩
  have he : κ =ᵐ[μ] η' := finite_kernel_eq_of_tests μ κ η' fun G hG => by
    rw [h G hG]
    change _ = ∫⁻ x, ∫⁻ y, G (x, y) ∂(k • η x) ∂μ
    simp only [lintegral_smul_measure]
    exact (lintegral_const_mul' _ _ hk.ne).symm
  obtain ⟨x, hx, hpx⟩ := (he.and hp).exists
  have hk1 : k = 1 := by
    have H := congrArg (fun ν : Measure Y => ν univ) hx
    change κ x univ = k * η x univ at H
    simpa only [hpx.1, hpx.2, mul_one] using H.symm
  refine ⟨hk1, he.mono fun x hx => ?_⟩
  change κ x = k • η x at hx
  simpa only [hk1, one_smul] using hx

end CriticalFK.P469

#print axioms CriticalFK.P469.finite_kernel_eq_of_tests
#print axioms CriticalFK.P469.kernel_eq_of_proportional_tests
