import CriticalFK.P1208Limit
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2ConditionalGaussian

/-! P1208: a full record on the random window, with a harmonic mean, from fresh directions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N21_2
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

section Kernel
variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P] {K : Ω → PlaneField} {r : Ω → X} {G : Set X}

theorem kernel_gauss (hK : Measurable K) (hr : Measurable r) (hG : MeasurableSet G)
    {m v : X → ℝ} (hm : Measurable m) (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (φ : PlaneTest)
    (hc : ∀ (a : ℝ) (A : Set X), MeasurableSet A → A ⊆ G →
      ∫ ω in r ⁻¹' A, cis (a * K ω φ) ∂P =
        ∫ ω in r ⁻¹' A, charGaussian (a * m (r ω)) (a ^ 2 * v (r ω)) ∂P) :
    ∀ᵐ ω ∂P, r ω ∈ G → (condDistrib K r P (r ω)).map (fun f => f φ) =
      gaussianReal (m (r ω)) (v (r ω)).toNNReal := by
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  letI : Nonempty PlaneField := ⟨0⟩
  have hQ : ∀ a : ℚ, ∀ᵐ ω ∂P, r ω ∈ G → ∫ f, cis ((a : ℝ) * f φ) ∂condDistrib K r P (r ω) =
      charGaussian ((a : ℝ) * m (r ω)) ((a : ℝ) ^ 2 * v (r ω)) := fun a => by
    have hf : Measurable fun g : PlaneField => cis ((a : ℝ) * g φ) :=
      P1155.cis_meas.comp ((measurable_distOn_apply φ).const_mul _)
    have hi : Integrable (fun ω => cis ((a : ℝ) * K ω φ)) P :=
      P1155.cis_int (((measurable_distOn_apply φ).comp hK).const_mul _)
    have he := condExp_ae_eq_integral_condDistrib (μ := P) hr hK.aemeasurable hf.stronglyMeasurable hi
    have hR : Measurable fun x => charGaussian ((a : ℝ) * m x) ((a : ℝ) ^ 2 * v x) :=
      P201.charG_cont.measurable.comp ((hm.const_mul _).prodMk (hv.const_mul _))
    have hRb : ∀ x, ‖charGaussian ((a : ℝ) * m x) ((a : ℝ) ^ 2 * v x)‖ ≤ 1 := fun x =>
      P201.norm_charG (mul_nonneg (sq_nonneg _) (hv0 x))
    let R : Ω → ℂ := fun ω => charGaussian ((a : ℝ) * m (r ω)) ((a : ℝ) ^ 2 * v (r ω))
    have hRi : Integrable R P := Integrable.of_bound (hR.comp hr).aestronglyMeasurable 1
      (ae_of_all _ fun ω => hRb _)
    have hG' : MeasurableSet[mX.comap r] (r ⁻¹' G) := ⟨G, hG, rfl⟩
    have hle : mX.comap r ≤ mΩ := hr.comap_le
    have h1 : (r ⁻¹' G).indicator R =ᵐ[P]
        P[(r ⁻¹' G).indicator (fun ω => cis ((a : ℝ) * K ω φ)) | mX.comap r] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hle (hi.indicator (hr hG))
        (fun s _ _ => (hRi.indicator (hr hG)).integrableOn) ?_ ?_
      · rintro s ⟨A, hA, rfl⟩ _
        rw [setIntegral_indicator (hr hG), setIntegral_indicator (hr hG), ← preimage_inter]
        exact (hc a (A ∩ G) (hA.inter hG) inter_subset_right).symm
      · exact ((hR.comp (comap_measurable r)).indicator hG').stronglyMeasurable.aestronglyMeasurable
    filter_upwards [h1, condExp_indicator (μ := P) hi hG', he] with ω a1 a2 a3 hω
    rw [a2, indicator_of_mem (show ω ∈ r ⁻¹' G from hω),
      indicator_of_mem (show ω ∈ r ⁻¹' G from hω), a3] at a1
    exact a1.symm
  filter_upwards [ae_all_iff.2 hQ] with ω h hω
  exact gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (hv0 _) fun a => h a hω

/-- One measurable distribution of means. -/
theorem kernel_mean (hK : Measurable K) (hr : Measurable r) (hG : MeasurableSet G)
    {m v : PlaneTest → X → ℝ} (hm : ∀ φ, Measurable (m φ)) (hv : ∀ φ, Measurable (v φ))
    (hv0 : ∀ φ x, 0 ≤ v φ x)
    (hc : ∀ (φ : PlaneTest) (a : ℝ) (A : Set X), MeasurableSet A → A ⊆ G →
      ∫ ω in r ⁻¹' A, cis (a * K ω φ) ∂P =
        ∫ ω in r ⁻¹' A, charGaussian (a * m φ (r ω)) (a ^ 2 * v φ (r ω)) ∂P) :
    ∃ g : X → PlaneField, Measurable g ∧ ∀ φ, ∀ᵐ ω ∂P, r ω ∈ G → g (r ω) φ = m φ (r ω) := by
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  letI : Nonempty PlaneField := ⟨0⟩
  refine ⟨kernelMean ⊤ (condDistrib K r P), measurable_kernelMean ⊤ _, fun φ => ?_⟩
  obtain ⟨c, hc'⟩ := exists_comb_tendsto_all φ
  have hs := fun ψ : PlaneTest => kernel_gauss hK hr hG (hm ψ) (hv ψ) (hv0 ψ) ψ (hc ψ)
  filter_upwards [ae_all_iff.2 fun j : CoordJ => hs (comb ⊤ j),
    ae_all_iff.2 fun n : ℕ => hs (comb ⊤ (c n) - φ), hs φ] with ω hC hD hφ hω
  exact kernelMean_test (fun j => ⟨_, _, hC j hω⟩) φ (hφ hω) c hc' (fun n => ⟨_, _, hD n hω⟩)

end Kernel

/-- What is recorded of the field besides its part in the window. -/
def rest {Ω : Type} (K : Ω → PlaneField) (W : Ω → Window) (φ : PlaneTest) (ω : Ω) : ℝ := K ω φ - Dlim K W φ ω

/-- The record: the old one and the rest of the field. -/
def recd {Ω : Type} (𝒥 : MeasurableSpace Ω) (K : Ω → PlaneField) (W : Ω → Window) : MeasurableSpace Ω :=
  𝒥 ⊔ ⨆ φ, MeasurableSpace.comap (rest K W φ) inferInstance

end CriticalFK.P1208
