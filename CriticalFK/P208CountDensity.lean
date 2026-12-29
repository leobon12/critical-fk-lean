import CriticalFK.P208CarpetJoint
import CriticalFK.P205Density

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- A bounded change of density preserves finite expected counts.
No uniform bound on the individual counting measure is required. -/
theorem count_lintegral_finite_of_density {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {q f : X → ℝ≥0∞} (hq : Measurable q) (hf : Measurable f)
    (he : ν = μ.withDensity q) {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ᵐ x ∂μ, q x ≤ C) (hfin : ∫⁻ x, f x ∂μ < ∞) :
    ∫⁻ x, f x ∂ν < ∞ := by
  rw [he, lintegral_withDensity_eq_lintegral_mul _ hq hf]
  refine lt_of_le_of_lt (lintegral_mono_ae
    (hbound.mono fun x hx => mul_le_mul' hx (le_refl (f x)))) ?_
  rw [lintegral_const_mul _ hf]
  exact ENNReal.mul_lt_top hC hfin

/-- Setting infinite values to zero only decreases a counting kernel. -/
theorem finitePart_le {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) (x : X) : finitePart K x ≤ K x := by
  rw [finitePart_apply]
  split_ifs
  · exact le_rfl
  · exact bot_le

/-- The local loop kernel has finite expected mass under the ordinary
quotient-field marginal whenever its original Campbell window is finite. -/
theorem local_count_lintegral_finite {H : Window}
    (Γ : Kernel AuxiliaryField Wall) [IsSFiniteKernel Γ]
    [IsFiniteMeasure (auxiliaryLaw.compProd Γ)]
    (K : Kernel (LocalAuxiliaryField H) Wall)
    (he : ∀ᵐ J ∂auxiliaryLaw, Γ J = K (localField H J)) :
    ∫⁻ j, K j univ ∂auxiliaryLaw.map (localField H) < ∞ := by
  rw [lintegral_map (K.measurable_coe .univ) (localField_measurable H)]
  have hi : (∫⁻ J, K (localField H J) univ ∂auxiliaryLaw) =
      (auxiliaryLaw.compProd Γ) univ := by
    rw [Measure.compProd_apply .univ]
    apply lintegral_congr_ae
    filter_upwards [he] with J hJ
    rw [hJ]
    rfl
  rw [hi]
  exact measure_lt_top _ _

/-- Counts of loops in a compact interior collar have finite expectation
under every constant-data domain field. The density bound is the closed
theorem `P205.U6_1e_of`, not a new hypothesis. -/
theorem interior_count_finite {U H V : Window} (hU : ZBAdmissible U)
    (hV : IsCompact (closure (points V))) (hVU : closure (points V) ⊆ points U)
    (hHV : closure (points H) ⊆ points V) (hHU : H ≤ U)
    (Γ : Kernel AuxiliaryField Wall) [IsSFiniteKernel Γ]
    [IsFiniteMeasure (auxiliaryLaw.compProd Γ)]
    (K : Kernel (LocalAuxiliaryField H) Wall)
    (he : ∀ᵐ J ∂auxiliaryLaw, Γ J = K (localField H J)) (c : ℝ) :
    IsFiniteMeasure ((gffLaw U (fun _ => c)).compProd
      (finitePart (realLocalCount hHU K))) := by
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw hU (locallyIntegrableOn_const _)
  obtain ⟨C, hC, h⟩ := P205.U6_1e_of U H V hU hV hVU hHV
  obtain ⟨q, hq, hlaw, hb⟩ := h c
  have hi := count_lintegral_finite_of_density hq (K.measurable_coe .univ)
    hlaw hC hb (local_count_lintegral_finite Γ K he)
  have hm : Measurable (fun T : Fld U => reduceField commonPeriod (restrictField H T)) :=
    (Lib.N22_1Fin.measurable_reduceField commonPeriod).comp (P201.res_meas hHU)
  rw [lintegral_map (K.measurable_coe .univ) hm] at hi
  refine ⟨?_⟩
  rw [Measure.compProd_apply .univ]
  refine lt_of_le_of_lt (lintegral_mono fun T => ?_) hi
  exact finitePart_le (realLocalCount hHU K) T univ

end CriticalFK.P208
