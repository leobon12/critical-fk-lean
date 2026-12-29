import CriticalFK.P203FairJoint

/-! The fair-sign identity with a nonnegative measurable weight read from
the unsigned layer. This form can be integrated against descendant laws. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10

theorem fair_selected_weight
    {X : Type*} [MeasurableSpace X] {U : Window}
    (hU : IsDirichletDomain U) {c : ℝ} (hfair : S43.FairLabels U c) {n : ℕ}
    (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    (T : Layer → X) (hTm : Measurable T)
    (hTt : ∀ A A', A.trace = A'.trace → T A = T A')
    {B : Set Layer} (hBm : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k))
    (ε : Fin n → Bool) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ A in {A | A ∈ B ∧ (fun k => layerSign c A (I A k)) = ε},
      f (T A) ∂S43.signedLayerLaw U c) =
      (1 / 2 : ℝ≥0∞) ^ n * ∫⁻ A in B, f (T A) ∂S43.signedLayerLaw U c := by
  let ν := S43.signedLayerLaw U c
  let L : Set Layer := {A | A ∈ B ∧ (fun k => layerSign c A (I A k)) = ε}
  have he : (ν.restrict L).map T = (1 / 2 : ℝ≥0∞) ^ n • (ν.restrict B).map T := by
    apply Measure.ext
    intro C hC
    rw [Measure.map_apply hTm hC, Measure.restrict_apply (hTm hC),
      Measure.smul_apply, smul_eq_mul, Measure.map_apply hTm hC,
      Measure.restrict_apply (hTm hC)]
    have hh := fair_selected_signs hU hfair I hIm hIt
      ((hTm hC).inter hBm)
      (fun A A' he => and_congr (by
        change T A ∈ C ↔ T A' ∈ C
        rw [hTt A A' he]) (hBt A A' he))
      (fun A h => hIi A h.2) (fun A h => hIa A h.2) ε
    convert hh using 1
    congr 1
    ext A
    simp only [L, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  change (∫⁻ A, f (T A) ∂ν.restrict L) = _
  rw [← lintegral_map hf hTm, he, lintegral_smul_measure,
    lintegral_map hf hTm]
  rfl

end CriticalFK.P203
