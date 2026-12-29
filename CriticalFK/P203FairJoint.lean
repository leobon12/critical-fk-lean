import CriticalFK.P203FairSelection
import Mathlib.Probability.Distributions.Uniform

/-! Joint law of an unsigned layer observation and finitely many signs.
The full unsigned observation is retained, not recoupled afterwards. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10

def fairSignLaw (n : ℕ) : Measure (Fin n → Bool) :=
  (PMF.uniformOfFintype (Fin n → Bool)).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (fairSignLaw n) := by
  unfold fairSignLaw
  infer_instance

theorem fairSignLaw_singleton {n : ℕ} (ε : Fin n → Bool) :
    fairSignLaw n {ε} = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [fairSignLaw, PMF.toMeasure_apply_singleton _ ε (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp [ENNReal.inv_pow]

theorem selected_sign_law {U : Window} (hU : IsDirichletDomain U) {c : ℝ}
    (hfair : S43.FairLabels U c) {n : ℕ}
    (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    {B : Set Layer} (hBm : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k)) :
    ((S43.signedLayerLaw U c).restrict B).map
      (fun A => fun k => layerSign c A (I A k)) =
        S43.signedLayerLaw U c B • fairSignLaw n := by
  apply Measure.ext_of_singleton
  intro ε
  rw [Measure.map_apply (measurable_selected_signs c hIm) (measurableSet_singleton _),
    Measure.restrict_apply ((measurable_selected_signs c hIm) (measurableSet_singleton _)),
    Measure.smul_apply, smul_eq_mul, fairSignLaw_singleton, mul_comm]
  convert fair_selected_signs hU hfair I hIm hIt hBm hBt hIi hIa ε using 1
  congr 1
  ext A
  exact and_comm

/-- Testing every singleton in a countable second coordinate suffices for
a product identity, with no countability assumption on the first space. -/
theorem measure_eq_prod_of_singleton_slices
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ]
    (ν : Measure X) (ρ : Measure Y) [SFinite ν] [SFinite ρ]
    (h : ∀ C, MeasurableSet C → ∀ y, μ (C ×ˢ {y}) = ν C * ρ {y}) :
    μ = ν.prod ρ := by
  apply Measure.ext_prod
  intro C D hC hD
  have he : (μ.restrict (Prod.fst ⁻¹' C)).map Prod.snd = ν C • ρ := by
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.map_apply measurable_snd (measurableSet_singleton _),
      Measure.restrict_apply (measurable_snd (measurableSet_singleton _)),
      Measure.smul_apply, smul_eq_mul]
    convert h C hC y using 1
    congr 1
    ext p
    exact and_comm
  have hh := congrArg (fun m : Measure Y => m D) he
  rw [Measure.map_apply measurable_snd hD,
    Measure.restrict_apply (measurable_snd hD), Measure.smul_apply, smul_eq_mul] at hh
  rw [Measure.prod_prod]
  convert hh using 1
  congr 1
  ext p
  exact and_comm

theorem selected_signs_joint_law
    {X : Type*} [MeasurableSpace X] {U : Window}
    (hU : IsDirichletDomain U) {c : ℝ} (hfair : S43.FairLabels U c) {n : ℕ}
    (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    (X₀ : Layer → X) (hXm : Measurable X₀)
    (hXt : ∀ A A', A.trace = A'.trace → X₀ A = X₀ A')
    {B : Set Layer} (hBm : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k)) :
    ((S43.signedLayerLaw U c).restrict B).map
      (fun A => (X₀ A, fun k => layerSign c A (I A k))) =
      (((S43.signedLayerLaw U c).restrict B).map X₀).prod (fairSignLaw n) := by
  have hA := P201.two_map hU c
  letI : IsProbabilityMeasure (gffLaw U (fun _ => c)) := by
    have hP := hA.2.1
    letI := hP
    have hf := hA.2.2.1
    rw [← hf]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (S43.signedLayerLaw U c) :=
    (Measure.isProbabilityMeasure_map_iff hA.1.aemeasurable).2 inferInstance
  apply measure_eq_prod_of_singleton_slices
  intro C hC ε
  rw [Measure.map_apply (hXm.prodMk (measurable_selected_signs c hIm))
      (hC.prod (measurableSet_singleton ε)),
    Measure.restrict_apply
      ((hXm.prodMk (measurable_selected_signs c hIm))
        (hC.prod (measurableSet_singleton ε))),
    Measure.map_apply hXm hC, Measure.restrict_apply (hXm hC), fairSignLaw_singleton]
  have hf := fair_selected_signs hU hfair I hIm hIt
    (hBm.inter (hXm hC))
    (fun A A' he => and_congr (hBt A A' he) (by
      change X₀ A ∈ C ↔ X₀ A' ∈ C
      rw [hXt A A' he]))
    (fun A h => hIi A h.1) (fun A h => hIa A h.1) ε
  convert hf using 1
  · congr 1
    ext A
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_ofPred_eq]
    tauto
  · rw [mul_comm]
    congr 1
    rw [inter_comm]

end CriticalFK.P203
