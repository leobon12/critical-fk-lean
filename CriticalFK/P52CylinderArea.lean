import CriticalFK.P52Weyl
import CriticalFK.P47Measurability
import MoT.S03S2G

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem ae_radial_continuous (a : ℝ) :
    ∀ᵐ ω ∂shapeLaw, Continuous (radialDeficit a ω) := by
  have h0 : ∀ᵐ w : MoT.HalfPath ∂MoT.wiener, w 0 = 0 :=
    MoT.isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hv : ∀ᵐ b ∂vectorWiener, ∀ i, b i 0 = 0 :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 3 => MoT.wiener) i).ae h0
  have h1 : Measure.QuasiMeasurePreserving (fun ω : ShapeSample => ω.1)
      shapeLaw vectorWiener := Measure.quasiMeasurePreserving_fst
  have h2 : Measure.QuasiMeasurePreserving (fun ω : ShapeSample => ω.2.1)
      shapeLaw vectorWiener :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
  filter_upwards [h1.ae hv, h2.ae hv] with ω hω1 hω2
  unfold radialDeficit
  refine Continuous.if_le ((MoT.continuous_condPos 1 a ω.1).comp (by fun_prop))
    ((MoT.continuous_condPos 1 a ω.2.1).comp (by fun_prop))
    continuous_const continuous_id fun t ht => ?_
  rw [← ht]
  simp [MoT.S03S2.condPos_zero hω1, MoT.S03S2.condPos_zero hω2]

theorem continuousOn_lognorm :
    ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) := by
  apply continuous_norm.continuousOn.log
  intro z hz
  have hz' : z ≠ 0 := by
    simpa [points, deletedPlane, win, isOpen_compl_singleton.interior_eq] using hz
  exact norm_ne_zero_iff.mpr hz'

theorem charged_shift (q : ℝ) (h : CylinderField) (c : ℝ) :
    chargedCylinder q (shift h c) = shift (chargedCylinder q h) c := by
  ext φ
  simp only [chargedCylinder, ContinuousLinearMap.sub_apply, MoT.S03F1.shift_eval]
  ring

theorem charged_shape (a : ℝ) (ω : ShapeSample) :
    chargedCylinder 2 (cylinderShape a ω) =
      chargedCylinder 2 (lateralField ω) +
        regular deletedPlane (fun z => -radialDeficit a ω (Real.log ‖z‖)) := by
  ext φ
  have hi := P47.radial_plane_locallyIntegrable a ω
  simp only [chargedCylinder, cylinderShape, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, Lib.N25_2.regular_apply hi,
    Lib.N25_2.regular_apply (show LocallyIntegrableOn
      (fun z => -radialDeficit a ω (Real.log ‖z‖)) (points deletedPlane) from hi.neg),
    neg_mul, integral_neg]
  ring

theorem cylinder_area_identification (H : L2_5) :
    ∀ᵐ ω ∂shapeLaw,
      criticalChaos (chargedCylinder 2 (criticalCylinderField ω)) =
        normalizedCylinderArea ω := by
  filter_upwards [ae_radial_continuous 0, H.2.1] with ω hc hω
  have hu := (hc.comp_continuousOn continuousOn_lognorm).neg
  have hm : Measurable (fun z : ℂ => -radialDeficit 0 ω (Real.log ‖z‖)) :=
    ((P47.measurable_radial_plane 0).comp (measurable_const.prodMk measurable_id)).neg
  have hmass : 0 < (criticalTotal ω).toReal :=
    ENNReal.toReal_pos hω.2.2.1.1.ne' hω.2.2.1.2.ne
  have hscale : ENNReal.ofReal (Real.exp (2 * (-Real.log (criticalTotal ω).toReal / 2))) =
      (criticalTotal ω)⁻¹ := by
    rw [show 2 * (-Real.log (criticalTotal ω).toReal / 2) =
      -Real.log (criticalTotal ω).toReal by ring, Real.exp_neg, Real.exp_log hmass,
      ENNReal.ofReal_inv_of_pos hmass, ENNReal.ofReal_toReal hω.2.2.1.2.ne]
  rw [criticalCylinderField, charged_shift, criticalChaos_shift, charged_shape,
    criticalChaos_weyl _ hm hu, hscale]
  congr 1
  congr 1
  funext z
  congr 2
  ring

#print axioms cylinder_area_identification
end CriticalFK.P52
