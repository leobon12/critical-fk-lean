import CriticalFK.P474TotalCharts
import CriticalFK.P474TameSplits

/-! All coordinates of the remaining component, including the prime labels. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem stateAt_meas
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ)
    {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => stateAt γ (P.disk x) (P.geo x) (T x) := by
  have hd := P.postDisk_meas γ hT
  have hs := P.tipPrime_meas hc hT
  have ht := P.targetPrime_meas hT
  have hf : Measurable fun x =>
      componentChart (targetComponent (P.disk x) (P.geo x) (T x)) := by
    apply measurable_pi_iff.2
    intro z
    simpa only [P.targetRegion_eq hT] using
      (P.targetRegion hT).chart_meas_all radialExtension_outside (measurable_const (a := z))
  have hb := hd.snd.snd
  have hm := (P91.measurable_mass.comp hb).ennreal_toReal
  have hp : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).prime := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro q
    exact P91.measurable_label.comp (hb.prodMk (ht.prodMk (measurable_const.div hm)))
  apply measurable_comap_iff.2
  exact (hd.prodMk hs).prodMk (hf.prodMk (hs.prodMk (ht.prodMk
    (hp.prodMk (measurable_subtype_coe.comp hb)))))

end CriticalFK.P474.TameSamples
