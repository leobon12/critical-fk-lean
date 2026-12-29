import CriticalFK.P719Plan

/-! A completion-measurable indicator can be used after identifying the
whole image measure. No pointwise choice of representatives is involved. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical

namespace CriticalFK.P890

/-- Superadditivity of the lower integral needs no measurability of the
individual summands. This is the direction needed for odd-cell losses. -/
theorem tsum_lintegral_le {X J : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : J → X → ℝ≥0∞) :
    (∑' j, ∫⁻ x, f j x ∂μ) ≤ ∫⁻ x, ∑' j, f j x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hf : (∑ j ∈ s, ∫⁻ x, f j x ∂μ) ≤ ∫⁻ x, ∑ j ∈ s, f j x ∂μ := by
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (add_le_add_right ih _).trans (le_lintegral_add _ _)
  exact hf.trans (lintegral_mono fun x => ENNReal.sum_le_tsum s)

theorem indicator_identity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → Y}
    (hu : AEMeasurable u μ)
    (h : ∀ g : Y → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (u x) ∂μ = ∫⁻ y, g y ∂ν)
    {E : Set Y} (hE : NullMeasurableSet E ν) :
    ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (u x) ∂μ = ν E := by
  have heq : μ.map u = ν := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map' hg.aemeasurable hu]
    exact h g hg
  have hm : AEMeasurable (E.indicator (fun _ => (1 : ℝ≥0∞))) (μ.map u) := by
    rw [heq]
    exact aemeasurable_const.indicator₀ hE
  rw [← lintegral_map' hm hu, heq]
  exact lintegral_indicator_one₀ hE

theorem indicator_bind_identity
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {κ : Z → Measure Y} {u : X → Y}
    (hu : AEMeasurable u μ) (hκ : AEMeasurable κ ν)
    (h : ∀ g : Y → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (u x) ∂μ = ∫⁻ z, ∫⁻ y, g y ∂κ z ∂ν)
    {E : Set Y} (hE : NullMeasurableSet E (ν.bind κ)) :
    ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (u x) ∂μ =
      ∫⁻ z, κ z E ∂ν := by
  have hf := aemeasurable_const.indicator₀ (f := fun _ : Y => (1 : ℝ≥0∞)) hE
  calc _ = (ν.bind κ) E := indicator_identity hu (fun g hg => by
          rw [Measure.lintegral_bind hκ hg.aemeasurable]
          exact h g hg) hE
    _ = ∫⁻ y, E.indicator (fun _ => (1 : ℝ≥0∞)) y ∂ν.bind κ :=
      (lintegral_indicator_one₀ hE).symm
    _ = ∫⁻ z, ∫⁻ y, E.indicator (fun _ => (1 : ℝ≥0∞)) y ∂κ z ∂ν :=
      Measure.lintegral_bind hκ hf
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hκ.ae_of_bind hf] with z hz
      exact lintegral_indicator_one₀ ((aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).1 hz)

end CriticalFK.P890

#print axioms CriticalFK.P890.indicator_bind_identity
#print axioms CriticalFK.P890.tsum_lintegral_le
