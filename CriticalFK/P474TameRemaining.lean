import CriticalFK.P474TameStates
import CriticalFK.P474TameInverse

/-! A measurable version of all post states on one full-measure set. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem remaining_version
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) (μ : Measure X) [SFinite μ] :
    ∃ R : X → ℝ≥0 → Option (Component S05.D), Measurable (Function.uncurry R) ∧
      ∀ᵐ x ∂μ, ∀ t, R x t = (run γ (P.disk x) (P.geo x)).remaining t := by
  obtain ⟨C, hC, heC⟩ := P.complete_version γ μ
  have hζ := P.duration_aemeasurable γ μ
  let Q : TameSamples (X × ℝ≥0) := {
    disk := fun p => P.disk p.1
    geo := fun p => P.geo p.1
    disk_meas := P.disk_meas.comp measurable_fst
    geo_meas := P.geo_meas.comp measurable_fst
    marks := fun p => P.marks p.1
    tame := fun p => P.tame p.1 }
  let R : X → ℝ≥0 → Option (Component S05.D) := fun x t =>
    if (t : ℝ≥0∞) < hζ.mk _ x then some (stateAt γ (P.disk x) (P.geo x) (C x t)) else none
  have hR : Measurable (Function.uncurry R) :=
    Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_ennreal
      (hζ.measurable_mk.comp measurable_fst))
      (MoT.measurable_some.comp (Q.stateAt_meas radialExtension_outside (fun p => hc p.1) γ hC))
      measurable_const
  refine ⟨R, hR, ?_⟩
  filter_upwards [heC, hζ.ae_eq_mk] with x hx hζx t
  simp only [R, run, hx, ← hζx]

theorem remaining_aemeasurable
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).remaining) μ := by
  obtain ⟨R, hR, heR⟩ := P.remaining_version radialExtension_outside hc γ μ
  have hm : Measurable R := measurable_pi_iff.2 fun t =>
    hR.comp (measurable_id.prodMk measurable_const)
  apply hm.aemeasurable.congr
  filter_upwards [heR] with x hx
  exact funext hx

theorem remaining_at_aemeasurable
    (radialExtension_outside : ∀ f z, 1 < ‖z‖ → S05.radialExtension f z = 0)
    (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) (μ : Measure X) [SFinite μ]
    {T : X → ℝ≥0} (hT : AEMeasurable T μ) :
    AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).remaining (T x)) μ := by
  obtain ⟨R, hR, heR⟩ := P.remaining_version radialExtension_outside hc γ μ
  have hm := hR.comp (measurable_id.prodMk hT.measurable_mk)
  apply hm.aemeasurable.congr
  filter_upwards [heR, hT.ae_eq_mk] with x hx ht
  exact (hx _).trans (congrArg (run γ (P.disk x) (P.geo x)).remaining ht.symm)

end CriticalFK.P474.TameSamples
