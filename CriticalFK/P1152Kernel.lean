import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Vanishing integrals over the sets of a countably generated sigma-algebra
pass to almost every fibre of a map which is measurable for it,
simultaneously for all of its sets. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace CriticalFK.P1152

theorem ae_condDistrib_setIntegral_one {Ω B : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [mB : MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {X : Ω → B} (hX : Measurable[m] X) {F : Ω → ℂ} (hF : Integrable F P)
    {A : Set Ω} (hA : MeasurableSet[m] A)
    (h0 : ∀ C : Set Ω, MeasurableSet[m] C → C ⊆ A → ∫ y in C, F y ∂P = 0) :
    ∀ᵐ x ∂P, ∫ y in A, F y ∂condDistrib id X P (X x) = 0 := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hA' : MeasurableSet A := hm _ hA
  have hI : Integrable (A.indicator F) P := hF.indicator hA'
  have h1 := condExp_ae_eq_integral_condDistrib_id (μ := P) hX' hI
  have h2 : (0 : Ω → ℂ) =ᵐ[P] P[A.indicator F | mB.comap X] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX'.comap_le hI
      (fun _ _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero
    rintro _ ⟨B', hB, rfl⟩ -
    rw [setIntegral_indicator hA']
    simp only [Pi.zero_apply, integral_zero]
    exact (h0 _ (@MeasurableSet.inter _ m _ _ (hX hB) hA) inter_subset_right).symm
  filter_upwards [h1, h2] with x h1 h2
  rw [← integral_indicator hA', ← h1, ← h2]
  rfl

theorem ae_condDistrib_setIntegral {Ω B ι : Type*} [Countable ι] (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [mB : MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hc : @MeasurableSpace.CountablyGenerated Ω m)
    (hm : m ≤ mΩ) {X : Ω → B} (hX : Measurable[m] X) {G : Set Ω} (hG : MeasurableSet[m] G)
    (F : ι → Ω → ℂ) (hF : ∀ j, Integrable (F j) P)
    (hF' : ∀ᵐ x ∂P, ∀ j, Integrable (F j) (condDistrib id X P (X x)))
    (h0 : ∀ j, ∀ A : Set Ω, MeasurableSet[m] A → A ⊆ G → ∫ y in A, F j y ∂P = 0) :
    ∀ᵐ x ∂P, ∀ A : Set Ω, MeasurableSet[m] A → A ⊆ G →
      ∀ j, ∫ y in A, F j y ∂condDistrib id X P (X x) = 0 := by
  obtain ⟨S, hS, hSm⟩ := hc.isCountablyGenerated
  let 𝒜 : Set (Set Ω) := generateSetAlgebra S
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have hgen : m = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq, hSm]
  have hsub : ∀ C ∈ 𝒜, MeasurableSet[m] C := fun C hC => by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hC
  have h1 : ∀ᵐ x ∂P, ∀ C ∈ 𝒜, ∀ j,
      ∫ y in C ∩ G, F j y ∂condDistrib id X P (X x) = 0 :=
    (ae_ball_iff (countable_generateSetAlgebra hS)).2 fun C hC => ae_all_iff.2 fun j =>
      ae_condDistrib_setIntegral_one m hm hX (hF j)
        (@MeasurableSet.inter _ m _ _ (hsub C hC) hG)
        fun D hD hDC => h0 j D hD (hDC.trans inter_subset_right)
  filter_upwards [h1, hF'] with x hx hI A hA hAG j
  generalize condDistrib id X P (X x) = Q at hx hI ⊢
  have hr : ∀ C : Set Ω, MeasurableSet[m] C →
      ∫ y in C ∩ G, F j y ∂Q = ∫ y in C, F j y ∂Q.restrict G := fun C hC => by
    rw [Measure.restrict_restrict (hm _ hC)]
  have hint : Integrable (F j) (Q.restrict G) := (hI j).restrict
  have hu := hx univ h𝒜.univ_mem j
  rw [hr univ (@MeasurableSet.univ _ m), Measure.restrict_univ] at hu
  have key : ∀ C : Set Ω, MeasurableSet[m] C → ∫ y in C, F j y ∂Q.restrict G = 0 := by
    intro C hC
    induction C, hC using MeasurableSpace.induction_on_inter hgen
      h𝒜.isSetRing.isSetSemiring.isPiSystem with
    | empty => simp
    | basic C hC => rw [← hr C (hsub C hC)]; exact hx C hC j
    | compl C hC h =>
      have := integral_add_compl (hm _ hC) hint
      rwa [h, hu, zero_add] at this
    | iUnion f hd hf h =>
      rw [integral_iUnion (fun i => hm _ (hf i)) hd hint.integrableOn]
      simp only [h, tsum_zero]
  have := key A hA
  rwa [← hr A hA, inter_eq_left.mpr hAG] at this

end CriticalFK.P1152
