import CriticalFK.P60MobiusLimit

noncomputable section
open MeasureTheory Set Filter Topology LQGMetric
open scoped ENNReal NNReal Classical Distributions
namespace CriticalFK.P60
open IGBlueprint

theorem samples_ae_raw {γ : ℝ} (hs : ST2.SubcriticalSetup γ) {P : PlaneField → Prop}
    (hP : ∀ᵐ h ∂ST2.ordinarySphere γ, P h) :
    ∀ᵐ s ∂ST2.subcriticalSamples γ, P s.1 := by
  obtain ⟨B, hsub, hB, hnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hzero : ST2.subcriticalSamples γ (Prod.fst ⁻¹' B) = 0 := by
    rw [ST2.subcriticalSamples, Measure.bind_apply (measurable_fst hB)
      hs.mark_kernel_measurable.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hBae : ∀ᵐ h ∂ST2.ordinarySphere γ, h ∉ B := ae_iff.2 (by simpa using hnull)
    filter_upwards [hBae] with h hh
    rw [Measure.map_apply (by fun_prop : Measurable fun p : Fin 3 → ST3.Sphere => (h, p)) (measurable_fst hB)]
    have he : (fun p : Fin 3 → ST3.Sphere => (h, p)) ⁻¹' (Prod.fst ⁻¹' B) = ∅ := by
      ext p
      simp [hh]
    rw [he, measure_empty]
    rfl
  exact ae_iff.2 (measure_mono_null (fun s hs => hsub hs) hzero)

theorem SubcriticalCircleReadings_of (hs : ST2.SubcriticalSetupAll) :
    ST4.SubcriticalCircleReadings := by
  intro γ hγ r hr
  have hsetup := hs γ hγ
  have hc := samples_ae_raw hsetup (sphere_chart_ae γ (4 - γ ^ 2) 1)
  filter_upwards [hc, hsetup.coordinate, hsetup.fresh_marks_distinct] with s hsc hco hdist
  exact mobius_reading hsc (ST2.normalizingMap_spec hdist).1 hco hr

end CriticalFK.P60
