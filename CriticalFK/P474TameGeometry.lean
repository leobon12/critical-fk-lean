import CriticalFK.P474GeometryFlags
import CriticalFK.P474TameLengths

/-! A simultaneous measurable version of the geometry after changing clocks. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem run_geometry_aemeasurable (hc : ∀ x, S44.Steady (P.geo x))
    (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).geometry) μ := by
  obtain ⟨C, hC, heC⟩ := P.complete_version γ μ
  let Q : TameSamples (X × ℝ≥0) := {
    disk := fun p => P.disk p.1
    geo := fun p => P.geo p.1
    disk_meas := P.disk_meas.comp measurable_fst
    geo_meas := P.geo_meas.comp measurable_fst
    marks := fun p => P.marks p.1
    tame := fun p => P.tame p.1 }
  let G : X → Geometry := fun x => { P.geo x with
    full := parentTrace (P.disk x) (P.geo x)
    trunk := fun t => parentTrace (P.disk x) (P.geo x) (C x t)
    clock := fun t => (P.clock γ (x, t)).toNNReal
    complete := C x }
  have hd : Measurable (Function.uncurry fun x => (G x).driver) := by
    have hm := measurable_uncurry_of_continuous_of_measurable
      (fun x => (hc x).2.2.1) (fun t => (P106.measurable_driver t).comp P.geo_meas)
    exact hm.comp measurable_swap
  have hw : Measurable (Function.uncurry fun x => (G x).force) := by
    have hm := measurable_uncurry_of_continuous_of_measurable
      (fun x => (hc x).2.2.2) (fun t => (P106.measurable_force t).comp P.geo_meas)
    exact hm.comp measurable_swap
  have he : Measurable fun x => (G x).excursion := by
    change Measurable fun x => (P.geo x).excursion
    exact measurable_pi_iff.2 fun n => (P106.measurable_excursion n).comp P.geo_meas
  have hG : AEMeasurable G μ := geometry_aemeasurable_joint μ
    (Q.trace_meas measurable_snd) (Q.trace_meas hC) hd hw
    (measurable_pi_iff.2 fun t =>
      ((P.clock_meas γ).comp (measurable_id.prodMk measurable_const)).real_toNNReal)
    (measurable_pi_iff.2 fun t => hC.comp (measurable_id.prodMk measurable_const))
    he
  apply hG.congr
  filter_upwards [heC] with x hx
  have hCx : C x = completeAt γ (P.disk x) (P.geo x) := funext hx
  simp only [G, run, hCx, P.clock_eq]

end CriticalFK.P474.TameSamples
