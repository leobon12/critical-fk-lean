import CriticalFK.P49CenteredScalar
import CriticalFK.P49TiltedLaw
import CriticalFK.P11SampleFacts
import CriticalFK.ST2Named

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P49
open ST2 S01

def rawShiftState (γ : ℝ) (h : PlaneField) : State :=
  (scalarize (QGamma γ) (shift h (cGamma γ)), probabilityVersion (originalArea γ h))

theorem measurable_shift (c : ℝ) : Measurable (fun h : PlaneField => shift h c) :=
  MoT.S03S2.meas_add measurable_id measurable_const

theorem measurable_originalArea (γ : ℝ) : Measurable (originalArea γ) :=
  (Measure.measurable_map pt measurable_pt).comp (MoT.S04C3.meas_plane γ)

theorem measurable_rawShiftState (γ : ℝ) : Measurable (rawShiftState γ) :=
  measurable_state_pair ((P11.measurable_scalarize _).comp (measurable_shift _))
    (measurable_originalArea γ)

theorem centered_regular_of_joint_law (γ : ℝ) (hs : SubcriticalSetup γ)
    (hc : AEMeasurable (centeredPlaneField γ) (tiltedShapeLaw γ))
    (he : (ordinarySphere γ).map (fun h => (shift h (cGamma γ), originalArea γ h)) =
      (tiltedShapeLaw γ).map (fun ω => (centeredPlaneField γ ω,
        ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt))) :
    ∀ᵐ ω ∂tiltedShapeLaw γ, ∃ H, localField (QGamma γ) H = centeredPlaneField γ ω := by
  have hm := ((P11.measurable_localField (QGamma γ)).measurableEmbedding
    (P11.localField_injective _)).measurableSet_range
  have hpair : Measurable (fun h : PlaneField => (shift h (cGamma γ), originalArea γ h)) :=
    (measurable_shift _).prodMk (measurable_originalArea γ)
  have hraw : ∀ᵐ h ∂ordinarySphere γ, shift h (cGamma γ) ∈ range (localField (QGamma γ)) := by
    filter_upwards [hs.raw_regular] with h hh
    obtain ⟨H, rfl⟩ := hh
    exact P11.localField_shift _ _ _
  have hpush := (ae_map_iff hpair.aemeasurable (measurable_fst hm)).mpr hraw
  rw [he] at hpush
  have harea : Measurable (fun ω => ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt) :=
    (Measure.measurable_map pt measurable_pt).comp (measurable_subcriticalArea γ)
  exact ae_of_ae_map (hc.prodMk harea.aemeasurable) hpush

theorem rawShiftState_law (γ : ℝ) (hs : SubcriticalSetup γ)
    (hc : AEMeasurable (centeredPlaneField γ) (tiltedShapeLaw γ))
    (he : (ordinarySphere γ).map (fun h => (shift h (cGamma γ), originalArea γ h)) =
      (tiltedShapeLaw γ).map (fun ω => (centeredPlaneField γ ω,
        ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt)))
    (hr : ∀ᵐ ω ∂shapeLaw, RoundCylinderRep (QGamma γ) (cylinderField γ ω)
      (subcriticalCylinderState γ ω).1) :
    (ordinarySphere γ).map (rawShiftState γ) =
      (tiltedShapeLaw γ).map (subcriticalCylinderState γ) := by
  let G : PlaneField × Measure Sphere → State :=
    fun x => (scalarize (QGamma γ) x.1, probabilityVersion x.2)
  have hG : Measurable G :=
    measurable_state_pair ((P11.measurable_scalarize _).comp measurable_fst) measurable_snd
  have hpair : Measurable (fun h : PlaneField => (shift h (cGamma γ), originalArea γ h)) :=
    (measurable_shift _).prodMk (measurable_originalArea γ)
  have harea : Measurable (fun ω => ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt) :=
    (Measure.measurable_map pt measurable_pt).comp (measurable_subcriticalArea γ)
  have hT := hc.prodMk harea.aemeasurable
  have he' := congrArg (fun μ => μ.map G) he
  rw [Measure.map_map hG hpair,
    hG.aemeasurable.map_map_of_aemeasurable hT] at he'
  change (ordinarySphere γ).map (rawShiftState γ) = _ at he'
  rw [he']
  apply Measure.map_congr
  have hdom : tiltedShapeLaw γ ≪ shapeLaw := withDensity_absolutelyContinuous _ _
  filter_upwards [centered_regular_of_joint_law γ hs hc he,
    hdom.ae_le hr, hdom.ae_le (radialDeficit_good.mono fun ω hω => hω (drift γ))] with ω hreg hrep hgood
  apply Prod.ext
  · exact scalarize_centeredPlaneField γ hgood hreg hrep
  · rfl

end CriticalFK.P49
