import CriticalFK.P1049Outline
import CriticalFK.P1049Kernel

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1049
open S49 ST3 P719 P890

theorem ae_eq_of_envelope {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E B Z : Set X} (hsub : symmDiff E B ⊆ Z) (hz : μ Z = 0) : E =ᵐ[μ] B :=
  measure_symmDiff_eq_zero_iff.1 (measure_mono_null hsub hz)

theorem representatives_of : Representatives := by
  intro marks P reg n a b ha hab
  obtain ⟨B, hB, heq⟩ := reg.nullMeasurable n a b ha hab
    (coreMixture marks) inferInstance
  obtain ⟨Z, hsub, hZ, hz⟩ := exists_measurable_superset_of_null
    (measure_symmDiff_eq_zero_iff.2 heq)
  have hz' : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l Z = 0 := by
    change (volume.restrict (Ioi (0 : ℝ))).bind positiveCore Z = 0 at hz
    rw [Measure.bind_apply hZ (measurable_positiveCore marks).aemeasurable] at hz
    have h := (lintegral_eq_zero_iff
      ((Measure.measurable_coe hZ).comp (measurable_positiveCore marks))).1 hz
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with l hl hlpos
    change 0 < l at hlpos
    simpa only [Function.comp_apply, positiveCore, ite_eq_left hlpos, Pi.zero_apply] using hl
  refine ⟨?_, B, Z, hB, hZ, hsub, hz'⟩
  apply ((Measure.measurable_coe hB).comp (measurable_positiveCore marks)).aemeasurable.congr
  filter_upwards [hz', ae_restrict_mem measurableSet_Ioi] with l hl hlpos
  change 0 < l at hlpos
  change positiveCore l B = coreLaw l (failure P n a b)
  rw [positiveCore, ite_eq_left hlpos]
  exact (measure_congr (ae_eq_of_envelope (coreLaw l) hsub hl)).symm

end CriticalFK.P1049

#print axioms CriticalFK.P1049.representatives_of
