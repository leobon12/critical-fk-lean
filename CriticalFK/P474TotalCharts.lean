import CriticalFK.P474GeneralFields

/-! Exterior values of component charts. The bridge records the previously
reported radial-extension repair; the closed-disk readout needs no bridge. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474
open S05

def closedComponentChart (U : Set ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then componentChart U z else 0

theorem componentChart_outside
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (U : Set ℂ) {z : ℂ} (hz : 1 < ‖z‖) : componentChart U z = 0 := by
  unfold componentChart
  split_ifs
  · exact radialExtension_outside _ _ hz
  · rfl

theorem closedComponentChart_eq
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (U : Set ℂ) : closedComponentChart U = componentChart U := by
  funext z
  by_cases hz : ‖z‖ ≤ 1
  · exact if_pos hz
  · rw [closedComponentChart, if_neg hz,
      componentChart_outside radialExtension_outside U (lt_of_not_ge hz)]

namespace ComponentSamples
variable {X : Type} [MeasurableSpace X] (V : ComponentSamples X)

def comp {Y : Type} [MeasurableSpace Y] (f : Y → X) (hf : Measurable f) :
    ComponentSamples Y where
  region := V.region ∘ f
  meas := V.meas.comp hf
  sub y := V.sub (f y)
  conn y := V.conn (f y)
  closed y := V.closed (f y)

theorem closedChart_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => closedComponentChart (points (V.region x)) (Z x) := by
  let A : Set X := {x | ‖Z x‖ ≤ 1}
  have hA : MeasurableSet A := measurableSet_le hZ.norm measurable_const
  have hp : Measurable fun x : A =>
      closedComponentChart (points (V.region x)) (Z x) := by
    have hm :=
      (V.comp (fun x : A => x.val) measurable_subtype_coe).chart_meas
        (hZ.comp measurable_subtype_coe) (fun x => x.property)
    convert hm using 1
    funext x
    exact ite_eq_left x.property
  have hn : Measurable fun x : {x // x ∉ A} =>
      closedComponentChart (points (V.region x)) (Z x) := by
    convert (measurable_const (a := (0 : ℂ))) using 1
    funext x
    exact if_neg x.property
  exact measurable_of_restrict_of_restrict_compl hA hp hn

theorem chart_meas_all
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => componentChart (points (V.region x)) (Z x) := by
  simpa only [closedComponentChart_eq radialExtension_outside] using V.closedChart_meas hZ

end ComponentSamples
end CriticalFK.P474
