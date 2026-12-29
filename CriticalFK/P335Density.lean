import CriticalFK.P30Flow
import Mathlib.Probability.Kernel.RadonNikodym

/-! P335: a measurable family of flows has a jointly measurable traffic density. -/
noncomputable section
open Set MeasureTheory Topology ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P335
open CriticalFK.S15

/-- Arclength, set to zero on the curves of infinite length. -/
def arcFin (γ : Curve ℂ) : Measure ℂ := if eVariationOn γ univ < ∞ then arcMeasure γ else 0

theorem measurable_arcFin : Measurable arcFin := by
  have hR : MeasurableSet {γ : Curve ℂ | eVariationOn γ univ < ∞} :=
    P30.measurable_variation univ measurableSet_Iio
  refine measurable_of_restrict_of_restrict_compl hR ?_ ?_
  · have he : ({γ : Curve ℂ | eVariationOn γ univ < ∞}).domRestrict arcFin =
        fun γ : {γ : Curve ℂ // eVariationOn γ univ < ∞} => arcMeasure γ.1 := by
      funext γ; exact if_pos γ.2
    rw [he]; exact P30.measurable_arcMeasure
  · have he : ({γ : Curve ℂ | eVariationOn γ univ < ∞}ᶜ).domRestrict arcFin = fun _ => 0 := by
      funext γ; exact if_neg γ.2
    rw [he]; exact measurable_const

theorem traffic_eq_arcFin {Q : Measure (Curve ℂ)} (h : ∀ᵐ γ : Curve ℂ ∂Q, eVariationOn γ univ < ∞) :
    traffic Q = Q.bind arcFin := by
  apply Measure.bind_congr_right
  filter_upwards [h] with γ hγ
  exact (if_pos hγ).symm

theorem joint_density_measure {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Measure ℂ)
    (hT : Measurable T) (hf : ∀ ω, T ω univ ≠ ∞) (ha : ∀ ω, T ω ≪ volume) :
    ∃ σ : Ω → ℂ → ℝ≥0∞, Measurable (Function.uncurry σ) ∧
      ∀ ω, volume.withDensity (σ ω) = T ω := by
  let c : Ω → ℝ≥0∞ := fun ω => T ω univ
  have hc : Measurable c := (Measure.measurable_coe MeasurableSet.univ).comp hT
  have hS : Measurable fun ω => (c ω)⁻¹ • T ω := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hc.inv.mul ((Measure.measurable_coe hB).comp hT)
  let κ : Kernel Ω ℂ := ⟨fun ω => (c ω)⁻¹ • T ω, hS⟩
  have hκ : ∀ ω, κ ω = (c ω)⁻¹ • T ω := fun _ => rfl
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun ω => by
    rw [hκ, Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_le_one _⟩⟩
  obtain ⟨ν, hν, hvν, hνv⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℂ)
  obtain ⟨r, hr, hrd⟩ : ∃ r : Ω → ℂ → ℝ≥0∞, Measurable (fun p : Ω × ℂ => r p.1 p.2) ∧
      ∀ ω, r ω =ᵐ[ν] (κ ω).rnDeriv ν :=
    ⟨Kernel.rnDeriv κ (Kernel.const Ω ν), Kernel.measurable_rnDeriv _ _, fun ω =>
      Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := Kernel.const Ω ν) (a := ω)⟩
  have hd : Measurable (ν.rnDeriv volume) := Measure.measurable_rnDeriv _ _
  have hrω : ∀ ω, Measurable (r ω) := fun ω => hr.comp measurable_prodMk_left
  refine ⟨fun ω => c ω • (ν.rnDeriv volume * r ω),
    (hc.comp measurable_fst).mul ((hd.comp measurable_snd).mul hr), fun ω => ?_⟩
  have h1 : κ ω ≪ ν := by
    rw [hκ]; exact ((ha ω).trans hvν).smul_left _
  have h2 : ν.withDensity (r ω) = κ ω := by
    rw [withDensity_congr_ae (hrd ω), Measure.withDensity_rnDeriv_eq _ _ h1]
  rw [withDensity_smul _ (hd.mul (hrω ω)), withDensity_mul _ hd (hrω ω),
    Measure.withDensity_rnDeriv_eq _ _ hνv, h2, hκ, smul_smul]
  by_cases h0 : c ω = 0
  · have : T ω = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
  · rw [ENNReal.mul_inv_cancel h0 (hf ω), one_smul]

theorem joint_density {Ω : Type*} [MeasurableSpace Ω] (Q : Ω → Measure (Curve ℂ))
    (hQ : Measurable Q) (τ : Ω → ℂ → ℝ≥0∞)
    (hτ : ∀ ω, IsTrafficDensity volume (Q ω) (τ ω)) (hi : ∀ ω, ∫⁻ z, τ ω z < ∞) :
    ∃ σ : Ω → ℂ → ℝ≥0∞, Measurable (Function.uncurry σ) ∧
      ∀ ω, IsTrafficDensity volume (Q ω) (σ ω) ∧ energy volume (σ ω) = energy volume (τ ω) := by
  have hTe : ∀ ω, (Q ω).bind arcFin = volume.withDensity (τ ω) := fun ω =>
    (traffic_eq_arcFin (hτ ω).2.1).symm.trans (hτ ω).2.2
  obtain ⟨σ, hσ, hw⟩ := joint_density_measure (fun ω => (Q ω).bind arcFin)
    ((Measure.measurable_bind' measurable_arcFin).comp hQ)
    (fun ω => by
      rw [hTe, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hi ω).ne)
    (fun ω => by rw [hTe]; exact withDensity_absolutelyContinuous _ _)
  have hσω : ∀ ω, Measurable (σ ω) := fun ω => hσ.comp measurable_prodMk_left
  refine ⟨σ, hσ, fun ω => ⟨⟨hσω ω, (hτ ω).2.1, ?_⟩, ?_⟩⟩
  · rw [hw, hTe]; exact (hτ ω).2.2
  · have hae : τ ω =ᵐ[volume] σ ω := (withDensity_eq_iff (hτ ω).1.aemeasurable
      (hσω ω).aemeasurable (hi ω).ne).1 ((hTe ω).symm.trans (hw ω).symm)
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]

end CriticalFK.P335
