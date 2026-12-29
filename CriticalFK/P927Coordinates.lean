import CriticalFK.P927Defs

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 P474 P474.TameSamples
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem closedState_meas
    (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ)
    {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => closedState (stateAt γ (P.disk x) (P.geo x) (T x)) := by
  have hd := P.postDisk_meas γ hT
  have hs := P.tipPrime_meas hc hT
  have ht := P.targetPrime_meas hT
  have hf : Measurable fun x =>
      closedComponentChart (targetComponent (P.disk x) (P.geo x) (T x)) := by
    apply measurable_pi_iff.2
    intro z
    simpa only [P.targetRegion_eq hT] using
      (P.targetRegion hT).closedChart_meas (measurable_const (a := z))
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

theorem remaining_version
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
    if (t : ℝ≥0∞) < hζ.mk _ x then some (closedState (stateAt γ (P.disk x) (P.geo x) (C x t))) else none
  have hR : Measurable (Function.uncurry R) :=
    Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_ennreal
      (hζ.measurable_mk.comp measurable_fst))
      (MoT.measurable_some.comp (closedState_meas Q (fun p => hc p.1) γ hC))
      measurable_const
  refine ⟨R, hR, ?_⟩
  filter_upwards [heC, hζ.ae_eq_mk] with x hx hζx t
  simp only [R, run, S05.run, hx, ← hζx]
  split_ifs <;> rfl

theorem remaining_aemeasurable
    (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).remaining) μ := by
  obtain ⟨R, hR, heR⟩ := remaining_version P hc γ μ
  have hm : Measurable R := measurable_pi_iff.2 fun t =>
    hR.comp (measurable_id.prodMk measurable_const)
  apply hm.aemeasurable.congr
  filter_upwards [heR] with x hx
  exact funext hx


end CriticalFK.P927
