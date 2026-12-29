import CriticalFK.P1208Limit
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2ConditionalGaussian

/-! P1326: one measurable distribution of means on any window `U` (compare `P1208Mean`, where the
window is the plane). -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N21_2
open scoped Real ENNReal NNReal
namespace CriticalFK.P1326
open S10

section Kernel
variable {U : Window} {Ω X : Type} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P] {K : Ω → Fld U} {r : Ω → X}

theorem kernel_gauss [StandardBorelSpace (Fld U)] [Nonempty (Fld U)]
    (hK : Measurable K) (hr : Measurable r)
    {m v : X → ℝ} (hm : Measurable m) (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (φ : Test U)
    (hc : ∀ (a : ℝ) (A : Set X), MeasurableSet A →
      ∫ ω in r ⁻¹' A, cis (a * K ω φ) ∂P =
        ∫ ω in r ⁻¹' A, charGaussian (a * m (r ω)) (a ^ 2 * v (r ω)) ∂P) :
    ∀ᵐ ω ∂P, (condDistrib K r P (r ω)).map (fun f => f φ) =
      gaussianReal (m (r ω)) (v (r ω)).toNNReal := by
  have hQ : ∀ a : ℚ, ∀ᵐ ω ∂P, ∫ f, cis ((a : ℝ) * f φ) ∂condDistrib K r P (r ω) =
      charGaussian ((a : ℝ) * m (r ω)) ((a : ℝ) ^ 2 * v (r ω)) := fun a => by
    have hf : Measurable fun g : Fld U => cis ((a : ℝ) * g φ) :=
      P1155.cis_meas.comp ((measurable_distOn_apply φ).const_mul _)
    have hi : Integrable (fun ω => cis ((a : ℝ) * K ω φ)) P :=
      P1155.cis_int (((measurable_distOn_apply φ).comp hK).const_mul _)
    have he := condExp_ae_eq_integral_condDistrib (μ := P) hr hK.aemeasurable hf.stronglyMeasurable hi
    have hR : Measurable fun x => charGaussian ((a : ℝ) * m x) ((a : ℝ) ^ 2 * v x) :=
      P201.charG_cont.measurable.comp ((hm.const_mul _).prodMk (hv.const_mul _))
    let R : Ω → ℂ := fun ω => charGaussian ((a : ℝ) * m (r ω)) ((a : ℝ) ^ 2 * v (r ω))
    have hRi : Integrable R P := Integrable.of_bound (hR.comp hr).aestronglyMeasurable 1
      (ae_of_all _ fun ω => P201.norm_charG (mul_nonneg (sq_nonneg _) (hv0 _)))
    have h1 : R =ᵐ[P] P[(fun ω => cis ((a : ℝ) * K ω φ)) | mX.comap r] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le hi
        (fun s _ _ => hRi.integrableOn) ?_ ?_
      · rintro s ⟨A, hA, rfl⟩ _
        exact (hc a A hA).symm
      · exact (hR.comp (comap_measurable r)).stronglyMeasurable.aestronglyMeasurable
    filter_upwards [h1, he] with ω a1 a3
    rw [a3] at a1
    exact a1.symm
  filter_upwards [ae_all_iff.2 hQ] with ω h
  exact gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (hv0 _) h

/-- One measurable distribution of means. -/
theorem kernel_mean (hK : Measurable K) (hr : Measurable r)
    {m v : Test U → X → ℝ} (hm : ∀ φ, Measurable (m φ)) (hv : ∀ φ, Measurable (v φ))
    (hv0 : ∀ φ x, 0 ≤ v φ x)
    (hc : ∀ (φ : Test U) (a : ℝ) (A : Set X), MeasurableSet A →
      ∫ ω in r ⁻¹' A, cis (a * K ω φ) ∂P =
        ∫ ω in r ⁻¹' A, charGaussian (a * m φ (r ω)) (a ^ 2 * v φ (r ω)) ∂P) :
    ∃ g : X → Fld U, Measurable g ∧ ∀ φ, ∀ᵐ ω ∂P, g (r ω) φ = m φ (r ω) := by
  let _ : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let _ : Nonempty (Fld U) := ⟨0⟩
  refine ⟨kernelMean U (condDistrib K r P), measurable_kernelMean U _, fun φ => ?_⟩
  obtain ⟨c, hc'⟩ := exists_comb_tendsto_all φ
  have hs := fun ψ : Test U => kernel_gauss hK hr (hm ψ) (hv ψ) (hv0 ψ) ψ (hc ψ)
  filter_upwards [ae_all_iff.2 fun j : CoordJ => hs (comb U j),
    ae_all_iff.2 fun n : ℕ => hs (comb U (c n) - φ), hs φ] with ω hC hD hφ
  exact kernelMean_test (fun j => ⟨_, _, hC j⟩) φ hφ c hc' (fun n => ⟨_, _, hD n⟩)

end Kernel

theorem kernel_mean_sub {U : Window} {Ω : Type} {𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒦 : 𝒦 ≤ mΩ) {K : Ω → Fld U} (hK : Measurable K)
    {m v : Test U → Ω → ℝ} (hm : ∀ φ, Measurable[𝒦] (m φ))
    (hv : ∀ φ, Measurable[𝒦] (v φ)) (hv0 : ∀ φ x, 0 ≤ v φ x)
    (hc : ∀ (φ : Test U) (a : ℝ) (A : Set Ω), MeasurableSet[𝒦] A →
      ∫ ω in A, cis (a * K ω φ) ∂P = ∫ ω in A, charGaussian (a * m φ ω) (a ^ 2 * v φ ω) ∂P) :
    ∃ g : Ω → Fld U, Measurable[𝒦] g ∧ ∀ φ, ∀ᵐ ω ∂P, g ω φ = m φ ω :=
  @kernel_mean U Ω Ω mΩ 𝒦 P _ K id hK h𝒦 m v hm hv hv0 hc

end CriticalFK.P1326
