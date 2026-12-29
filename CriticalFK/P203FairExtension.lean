import CriticalFK.P203TraceFibre

/-! Fair signs can be retained with an additional field observation when
its conditional law depends only on the first layer's trace. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

theorem fair_signs_with_observation (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} (hfair : S43.FairLabels U c)
    {Y : Type} [MeasurableSpace Y] (X : Fld U → Y) (hX : Measurable X)
    {n : ℕ} (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    {B : Set Layer} (hB : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k))
    {G : Set (Fld U)} (hG : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ G)
    (hconst : ∀ h ∈ G, ∀ k ∈ G, (rootLayer U c h).trace = (rootLayer U c k).trace →
      rootLayer U c h ∈ B →
      letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
      (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map X =
        (P202.fibre U (signedRootCoupling U c) (rootLayer U c k)).map X)
    (ε : Fin n → Bool) {D : Set Y} (hD : MeasurableSet D) :
    gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧
      (fun k => layerSign c (rootLayer U c h) (I (rootLayer U c h) k)) = ε ∧ X h ∈ D} =
    (1 / 2 : ℝ≥0∞) ^ n *
      gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧ X h ∈ D} := by
  letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
  let ν := S43.signedLayerLaw U c
  let f : Layer → ℝ≥0∞ := fun A => P202.fibre U (signedRootCoupling U c) A (X ⁻¹' D)
  let L : Set Layer := {A | A ∈ B ∧ (fun k => layerSign c A (I A k)) = ε}
  have hL : MeasurableSet L :=
    hB.inter ((measurable_selected_signs c hIm) (measurableSet_singleton _))
  obtain ⟨w, hw, he⟩ := trace_fibre_weight hF hU c X hX hB hBt hG hconst hD
  have hb : (∫⁻ A in B, f A ∂ν) = ∫⁻ A in B, w (traceCode A) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hB] with A hh hA
    exact (hh hA).symm
  have hl : (∫⁻ A in L, f A ∂ν) = ∫⁻ A in L, w (traceCode A) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hL] with A hh hA
    exact (hh hA.1).symm
  calc
    _ = ∫⁻ A in L, f A ∂ν := by
      convert layer_field_event (measurable_rootLayer hF.1 U c) hL (hX hD) using 1
      congr 1
      ext h
      exact and_assoc.symm
    _ = _ := hl
    _ = (1 / 2 : ℝ≥0∞) ^ n * ∫⁻ A in B, w (traceCode A) ∂ν :=
      fair_selected_weight (Or.inl hU) hfair I hIm hIt traceCode measurable_traceCode
        (fun A A' h => (traceCode_eq_iff A A').2 h) hB hBt hIi hIa ε w hw
    _ = (1 / 2 : ℝ≥0∞) ^ n * ∫⁻ A in B, f A ∂ν := by rw [hb]
    _ = _ := congrArg ((1 / 2 : ℝ≥0∞) ^ n * ·)
      (layer_field_event (measurable_rootLayer hF.1 U c) hB (hX hD)).symm

end CriticalFK.P203
