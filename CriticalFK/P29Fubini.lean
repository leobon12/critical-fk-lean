import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
open Set MeasureTheory Filter

namespace CriticalFK.P29

theorem integral_complex_horizontal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℂ → E) (hF : Integrable F) :
    (∫ z, F z) = ∫ y : ℝ, ∫ x : ℝ, F (Complex.mk x y) := by
  let m := Complex.volume_preserving_equiv_real_prod.symm
  calc
    _ = ∫ p : ℝ × ℝ, F (Complex.mk p.1 p.2) := (m.integral_comp' F).symm
    _ = _ := integral_prod_symm _ (m.integrable_comp_of_integrable hF)

theorem ae_complex_horizontal {P : ℂ → Prop} (h : ∀ᵐ z ∂(volume : Measure ℂ), P z) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), P (Complex.mk x y) := by
  have hp := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae h
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hp
  exact Measure.ae_ae_of_ae_prod hs

theorem ae_integrable_complex_horizontal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℂ → E} (hF : Integrable F) :
    ∀ᵐ y ∂(volume : Measure ℝ), Integrable (fun x : ℝ => F (Complex.mk x y)) := by
  exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
    hF).prod_left_ae

theorem integration_by_parts_of_horizontal_slices {A B : ℂ → ℂ}
    (hA : Integrable A) (hB : Integrable B)
    (h : ∀ᵐ y ∂(volume : Measure ℝ),
      (∫ x : ℝ, A (Complex.mk x y)) = -(∫ x : ℝ, B (Complex.mk x y))) :
    (∫ z, A z) = -(∫ z, B z) := by
  rw [integral_complex_horizontal A hA, integral_complex_horizontal B hB, ← integral_neg]
  exact integral_congr_ae h

end CriticalFK.P29
