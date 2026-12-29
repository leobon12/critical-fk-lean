import CriticalFK.S08StatementsPalmLimit

/-! P624: positive scale densities give the same class of null sets. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace CriticalFK.P624
open S08

/-- Write the mixture as one measurable image of a product. -/
theorem scaleMixture_eq_map {E : Type} [MeasurableSpace E] (μ : Measure E)
    [SFinite μ] (scale : ℝ → E → E)
    (hm : Measurable fun x : ℝ × E => scale x.1 x.2) (w : ℝ → ℝ≥0∞) :
    scaleMixture w scale μ =
      (((volume.restrict (Ioi (0 : ℝ))).withDensity w).prod μ).map
        (fun x => scale x.1 x.2) := by
  have hscl (A : ℝ) : Measurable (scale A) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hK : Measurable fun A => μ.map (scale A) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply (hscl _) hs]
    exact measurable_measure_prodMk_left (hm hs)
  ext s hs
  rw [scaleMixture, Measure.bind_apply hs hK.aemeasurable,
    Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  simp_rw [Measure.map_apply (hscl _) hs]
  rfl

theorem scaleDensity_ac {w w' : ℝ → ℝ≥0∞}
    (_hw : PositiveScaleDensity w) (hw' : PositiveScaleDensity w') :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity w) ≪
      ((volume.restrict (Ioi (0 : ℝ))).withDensity w') :=
  (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' hw'.1.aemeasurable
      (hw'.2.1.mono fun _ h => h.1.ne'))

/-- The generic measure-theoretic input is itself proved, so no named input is needed. -/
theorem U5_9_scale_class_of : S08.U5_9_scale_class := by
  intro E _ μ scale hμ hm w w' hw hw'
  let := hμ
  rw [scaleMixture_eq_map μ scale hm w, scaleMixture_eq_map μ scale hm w']
  exact ⟨((scaleDensity_ac hw hw').prod Measure.AbsolutelyContinuous.rfl).map hm,
    ((scaleDensity_ac hw' hw).prod Measure.AbsolutelyContinuous.rfl).map hm⟩

end CriticalFK.P624
