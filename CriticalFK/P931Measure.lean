import Mathlib.MeasureTheory.Measure.Prod

/-! Mapping a finite experiment followed by independent fresh noise. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.P931

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W]

private theorem measurable_fiber_map {ν : Measure Y} [SFinite ν]
    {F : X × Y → Z} (hF : Measurable F) :
    Measurable (fun x => ν.map (fun y => F (x, y))) := by
  have h := (Measure.measurable_map F hF).comp
    (Measurable.map_prodMk_left (ν := ν) (α := X))
  convert h using 1
  funext x
  exact (Measure.map_map hF measurable_prodMk_left).symm

/-- One measurable version on the product supplies one measurable version of
all the fiber laws outside a single null set. -/
theorem aemeasurable_fiber_map {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {F : X × Y → Z} (hF : AEMeasurable F (μ.prod ν)) :
    AEMeasurable (fun x => ν.map (fun y => F (x, y))) μ := by
  apply (measurable_fiber_map (ν := ν) hF.measurable_mk).aemeasurable.congr
  filter_upwards [Measure.ae_ae_of_ae_prod hF.ae_eq_mk] with x hx
  exact Measure.map_congr (Filter.EventuallyEq.symm hx)

/-- The fiber formula remains valid for an a.e. measurable readout. -/
theorem map_prod_eq_bind {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {F : X × Y → Z} (hF : AEMeasurable F (μ.prod ν)) :
    (μ.prod ν).map F = μ.bind (fun x => ν.map (fun y => F (x, y))) := by
  have hG := hF.measurable_mk
  have he : (μ.prod ν).map (hF.mk F) =
      μ.bind (fun x => ν.map (fun y => hF.mk F (x, y))) := by
    ext s hs
    rw [Measure.map_apply hG hs,
      Measure.bind_apply hs (measurable_fiber_map hG).aemeasurable,
      Measure.prod_apply (hG hs)]
    apply lintegral_congr
    intro x
    exact (Measure.map_apply (hG.comp measurable_prodMk_left) hs).symm
  calc
    (μ.prod ν).map F = (μ.prod ν).map (hF.mk F) := Measure.map_congr hF.ae_eq_mk
    _ = _ := he
    _ = _ := Measure.bind_congr_right <|
      (Measure.ae_ae_of_ae_prod hF.ae_eq_mk).mono fun x hx =>
        Measure.map_congr (Filter.EventuallyEq.symm hx)

/-- A universally measurable output can be read after resampling independent
noise while keeping an a.e. measurable parameter unchanged. -/
theorem map_parameter_prod {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {b : X → W} (hb : AEMeasurable b μ) {F : W × Y → Z}
    (hF : AEMeasurable F ((μ.map b).prod ν)) :
    ((μ.map b).prod ν).map F =
      μ.bind (fun x => ν.map (fun y => F (b x, y))) := by
  rw [map_prod_eq_bind hF]
  unfold Measure.bind
  rw [AEMeasurable.map_map_of_aemeasurable (aemeasurable_fiber_map hF) hb]
  rfl

end CriticalFK.P931
