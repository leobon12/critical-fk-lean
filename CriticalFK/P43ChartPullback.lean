import CriticalFK.S01StatementsInterfaces
import MoT.S03A4
import MoT.S03S2F
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P43
open S01

theorem exp_conf (V : Window) (hV : InjOn Complex.exp (points V)) :
    MoT.Conf Complex.exp V deletedPlane :=
  ⟨Complex.differentiable_exp.differentiableOn, hV,
    fun z _ => (MoT.S03F3.mem_deleted _).2 (Complex.exp_ne_zero z)⟩

theorem log_norm_continuous :
    ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
  continuous_norm.continuousOn.log
    (fun z hz => norm_ne_zero_iff.2 ((MoT.S03F3.mem_deleted z).1 hz))

/-- The total inverse is used only on the open image of the chart. -/
theorem exp_inverse_continuous (V : Window) (hV : InjOn Complex.exp (points V)) :
    ContinuousOn (Function.invFunOn Complex.exp (points V)) (Complex.exp '' points V) := by
  have ho : IsOpen (Complex.exp '' points V) := Complex.isOpenMap_exp _ V.isOpen
  refine (continuousOn_open_iff ho).2 fun O hO => ?_
  have he : Complex.exp '' points V ∩
      (Function.invFunOn Complex.exp (points V)) ⁻¹' O =
      Complex.exp '' (points V ∩ O) := by
    ext w
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      rw [mem_preimage, hV.leftInvOn_invFunOn hz] at h
      exact ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hz, by
        rw [mem_preimage, hV.leftInvOn_invFunOn hz]
        exact h⟩
  rw [he]
  exact Complex.isOpenMap_exp _ (V.isOpen.inter hO)

theorem pullArea_exp_apply (V : Window) (hV : InjOn Complex.exp (points V))
    (μ : Measure ℂ) (B : Set ℂ) (hB : MeasurableSet B) :
    pullArea V Complex.exp μ B = μ (Complex.exp '' (B ∩ points V)) := by
  have ho : IsOpen (Complex.exp '' points V) := Complex.isOpenMap_exp _ V.isOpen
  have hm := (exp_inverse_continuous V hV).aemeasurable (μ := μ) ho.measurableSet
  rw [pullArea, Measure.map_apply_of_aemeasurable hm hB,
    Measure.restrict_apply' ho.measurableSet]
  congr 1
  ext w
  constructor
  · rintro ⟨h, ⟨z, hz, rfl⟩⟩
    rw [mem_preimage, hV.leftInvOn_invFunOn hz] at h
    exact ⟨z, ⟨h, hz⟩, rfl⟩
  · rintro ⟨z, ⟨h, hz⟩, rfl⟩
    exact ⟨by rw [mem_preimage, hV.leftInvOn_invFunOn hz]; exact h,
      mem_image_of_mem _ hz⟩

/-- The logarithmic charge is precisely cancelled by the exponential chart. -/
theorem charged_exp_chart (V : Window) (hV : InjOn Complex.exp (points V))
    (γ : ℝ) (h : CylinderField) :
    MoT.chg γ V Complex.exp (chargedCylinder (ST2.QGamma γ) h) = cylinderChart V h := by
  have hf := exp_conf V hV
  have hc := log_norm_continuous.const_mul (ST2.QGamma γ)
  have he : (fun z : ℂ => -(ST2.QGamma γ * Real.log ‖Complex.exp z‖)) =
      fun z => -MoT.corr γ Complex.exp z := by
    funext z
    simp only [MoT.corr, Complex.deriv_exp]
    rfl
  unfold chargedCylinder cylinderChart
  rw [sub_eq_add_neg, ← MoT.S03S2.reg_neg (MoT.S03S2.loc_cont hc),
    MoT.S03S2.chg_eq γ hf,
    MoT.S03S2.comp_add hf h (u := fun z => -(ST2.QGamma γ * Real.log ‖z‖)) hc.neg, he,
    MoT.S03S2.reg_neg (MoT.S03S2.loc_cont (hf.corr_cont γ))]
  abel

/-- The chart rule as equality of measures, including support and normalization. -/
theorem charged_exp_area (V : Window) (hV : InjOn Complex.exp (points V))
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (h : CylinderField)
    (H : MoT.Sk03.AreaGood γ (chargedCylinder (ST2.QGamma γ) h)) :
    normalizedChaos γ (cylinderChart V h) = pullArea V Complex.exp (cylinderChaos γ h) := by
  obtain ⟨hg, he⟩ := MoT.S03A4.area_chart hγ H (exp_conf V hV)
  rw [charged_exp_chart V hV γ h] at hg he
  ext B hB
  rw [pullArea_exp_apply V hV _ B hB]
  simp only [normalizedChaos, cylinderChaos, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [← measure_inter_conull hg.lim.1]
  exact he _ inter_subset_right (hB.inter V.isOpen.measurableSet)

end CriticalFK.P43
