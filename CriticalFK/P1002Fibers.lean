import CriticalFK.P888Plan
import MoT.S04J1

/-! Conditional probability laws on a countably generated space. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1002

/-- A single full set suffices for equality of finite measure fibers. -/
theorem finite_fibers {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountablyGenerated B] (μ : Measure A)
    (K L : A → Measure B) (hK : ∀ a, IsFiniteMeasure (K a))
    (he : ∀ s, MeasurableSet s → ∀ᵐ a ∂μ, K a s = L a s) :
    ∀ᵐ a ∂μ, K a = L a := by
  have hA : IsSetAlgebra (S04J1.alg B) := isSetAlgebra_generateSetAlgebra
  filter_upwards [ae_all_iff.2 (fun s : S04J1.alg B =>
    he s.1 (S04J1.measurableSet_alg s))] with a ha
  let _ := hK a
  exact ext_of_generate_finite (S04J1.alg B) S04J1.gen_alg
    (fun s hs t ht _ => hA.inter_mem hs ht)
    (fun s hs => ha ⟨s, hs⟩) (ha ⟨univ, hA.univ_mem⟩)

/-- Product tests identify every probability fiber on one full set. -/
theorem probability_fibers {A B C : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace.CountablyGenerated C]
    (μ : Measure A) [SigmaFinite μ] (η : Measure B) [IsProbabilityMeasure η]
    (ν : Measure C) (T : A × B → C) (mT : Measurable T)
    (he : ∀ (F : A → ℝ≥0∞) (G : C → ℝ≥0∞), Measurable F → Measurable G →
      (∫⁻ p, F p.1 * G (T p) ∂μ.prod η) =
        (∫⁻ a, F a ∂μ) * ∫⁻ c, G c ∂ν) :
    ∀ᵐ a ∂μ, η.map (fun b => T (a, b)) = ν := by
  have hmean (G : C → ℝ≥0∞) (mG : Measurable G) :
      (fun a => ∫⁻ b, G (T (a, b)) ∂η) =ᵐ[μ] fun _ => ∫⁻ c, G c ∂ν := by
    have mg := mG.comp mT
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      mg.lintegral_prod_right' measurable_const fun s hs _ => ?_
    have mi : Measurable (s.indicator (1 : A → ℝ≥0∞)) := measurable_one.indicator hs
    have e := he _ G mi mG
    rw [lintegral_prod (fun p => s.indicator 1 p.1 * G (T p))
      ((mi.comp measurable_fst).mul mg).aemeasurable,
      lintegral_indicator_one hs] at e
    have hmul (a : A) :
        (∫⁻ b, s.indicator (1 : A → ℝ≥0∞) a * G (T (a, b)) ∂η) =
          s.indicator (1 : A → ℝ≥0∞) a * ∫⁻ b, G (T (a, b)) ∂η :=
      lintegral_const_mul _ (mg.comp measurable_prodMk_left)
    simp_rw [hmul] at e
    have ei : (fun a => s.indicator (1 : A → ℝ≥0∞) a *
        ∫⁻ b, G (T (a, b)) ∂η) =
        s.indicator (fun a => ∫⁻ b, G (T (a, b)) ∂η) := by
      funext a
      by_cases ha : a ∈ s <;> simp [ha]
    rw [ei, lintegral_indicator hs] at e
    simpa [mul_comm] using e
  apply finite_fibers μ (fun a => η.map (fun b => T (a, b))) (fun _ => ν)
    (fun _ => inferInstance)
  intro s hs
  filter_upwards [hmean (s.indicator 1) (measurable_one.indicator hs)] with a ha
  rw [← lintegral_map (g := fun b => T (a, b)) (measurable_one.indicator hs)
    (mT.comp measurable_prodMk_left), lintegral_indicator_one hs,
    lintegral_indicator_one hs] at ha
  exact ha

end CriticalFK.P1002
#print axioms CriticalFK.P1002.probability_fibers
