import CriticalFK.P43ChartPullback
import CriticalFK.F12ShapeBridge
import MoT.S03A9AD
import MoT.S03A6B

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P43
open S01

/-- The product sample retains the lateral field's conull area event. -/
theorem lateral_shape_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ ω ∂shapeLaw, MoT.Sk03.AreaGood γ (lateralField ω) := by
  have hg : ∀ᵐ h ∂lateralLaw,
      MoT.Sk03.AreaGood γ (restrictField deletedPlane h) :=
    ae_of_ae_map MoT.S03A6B.meas_rest.aemeasurable
      (MoT.S03A9A.area_good hγ MoT.S03A6B.loc_latD)
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hg)

/-- Radial Brownian paths and the logarithmic charge are continuous off the pole. -/
theorem charged_shape_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (a : ℝ) :
    ∀ᵐ ω ∂shapeLaw,
      MoT.Sk03.AreaGood γ (chargedCylinder (ST2.QGamma γ) (cylinderShape a ω)) := by
  filter_upwards [lateral_shape_good hγ, F12.shape_good_path a] with ω hg hω
  have hr : ContinuousOn (fun z : ℂ => radialDeficit a ω (Real.log ‖z‖))
      (points deletedPlane) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
      hω.1.neg.comp_continuousOn log_norm_continuous
  have hq := log_norm_continuous.const_mul (ST2.QGamma γ)
  have he : chargedCylinder (ST2.QGamma γ) (cylinderShape a ω) =
      lateralField ω + regular deletedPlane
        (fun z => -radialDeficit a ω (Real.log ‖z‖) - ST2.QGamma γ * Real.log ‖z‖) := by
    unfold chargedCylinder cylinderShape
    simp_rw [sub_eq_add_neg]
    rw [MoT.S03S2.reg_add
      (f := fun z => -radialDeficit a ω (Real.log ‖z‖))
      (g := fun z => -(ST2.QGamma γ * Real.log ‖z‖))
      (MoT.S03S2.loc_cont hr.neg) (MoT.S03S2.loc_cont hq.neg),
      MoT.S03S2.reg_neg (MoT.S03S2.loc_cont hr),
      MoT.S03S2.reg_neg (MoT.S03S2.loc_cont hq)]
    abel
  rw [he]
  exact (MoT.S03A2M.area_add hγ hg (hr.neg.sub hq)).1

/-- Flat cylinder area is exactly the pullback of exponential-coordinate area. -/
theorem CylinderChartCompatibility_of : CriticalFK.S01.CylinderChartCompatibility := by
  intro V hV
  refine ⟨MoT.S03F1.measurable_comp (exp_conf V hV), ?_⟩
  intro γ hγ a _
  filter_upwards [charged_shape_good hγ a] with ω hω
  exact charged_exp_area V hV hγ (cylinderShape a ω) hω

end CriticalFK.P43
