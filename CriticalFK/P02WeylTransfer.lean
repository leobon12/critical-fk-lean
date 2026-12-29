import CriticalFK.P02ReferenceWeyl
import CriticalFK.P02EventTransfer
import CriticalFK.P02ACBridge
import CriticalFK.P53SmoothClass
import GaussianLQG.LQG.Bridge.Basic

/-! Transfer of the Weyl identity through the field modulo constants. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

theorem weightedLength_scale (ξ : ℝ) (f : ℂ → ℝ) (d e : Distance U)
    (a : ℝ≥0∞) (he : ∀ p, e p = a * d p) (p : C(unitInterval, U)) :
    weightedLength ξ f e p = a * weightedLength ξ f d p := by
  simp only [weightedLength, he, ENNReal.mul_iSup, Finset.mul_sum, mul_left_comm]

theorem weylDistance_scale (ξ : ℝ) (f : ℂ → ℝ) (d e : Distance U)
    (a : ℝ≥0∞) (ha : a ≠ 0) (ha' : a ≠ ∞) (he : ∀ p, e p = a * d p) (x y : U) :
    weylDistance ξ f e x y = a * weylDistance ξ f d x y := by
  simp only [weylDistance, weightedLength_scale ξ f d e a he,
    ENNReal.mul_iInf_of_ne ha ha']

theorem weyl_property_shift (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (M : MetricRule) (hM : LocalMetricCore ξ D M) (f : ℂ → ℝ) (η : Fld U) (c : ℝ) :
    (∀ x y : U, M U (shift η c + regular U f) (x, y) =
      weylDistance ξ f (M U (shift η c)) x y) ↔
    (∀ x y : U, M U (η + regular U f) (x, y) =
      weylDistance ξ f (M U η) x y) := by
  have ha := (ENNReal.ofReal_pos.mpr (Real.exp_pos ((ξ : ℝ) * c))).ne'
  have hw (x y : U) := weylDistance_scale ξ f (M U η) (M U (shift η c))
    _ ha ENNReal.ofReal_ne_top (fun p => hM.homogeneous U η c p.1 p.2) x y
  simp only [P53.shift_add_field, hM.homogeneous, hw,
    ENNReal.mul_right_inj ha ENNReal.ofReal_ne_top]

theorem ac_patch_weyl (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M) (hU : (U : Set ℂ).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld U) (hh : Measurable h)
    (μ : Measure LQGMetric.DistC) [IsProbabilityMeasure μ]
    (hg : LQGMetric.IsWholePlaneGFF id μ)
    (hac : P.map (moduloConstants U ∘ h) ≪
      μ.map (moduloConstants U ∘ LQGMetric.restrictTo U)) (f : C(ℂ, ℝ)) :
    ∀ᵐ ω ∂P, ∀ x y : U,
      M U (h ω + regular U f) (x, y) = weylDistance ξ f (M U (h ω)) x y := by
  obtain ⟨ρ, hρ⟩ := P40.exists_pin U hU
  exact transfer_moduloConstants_property ρ hρ P μ h (LQGMetric.restrictTo U)
    hh (LQGMetric.measurable_restrictTo U) hac
    (fun η => ∀ x y : U, M U (η + regular U f) (x, y) =
      weylDistance ξ f (M U η) x y)
    (weyl_property_shift ξ D M hM f)
    (reference_weyl ξ D hD M hM μ id (GaussianLQG.isGFFPlusCont_of_isWholePlaneGFF hg) U f)

theorem locallyAC_add_smooth
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld U) (hh : LocallyAC U P h)
    (f : ℂ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    LocallyAC U P (fun ω => h ω + regular U f) := by
  have hm : Measurable (fun η : Fld U => η + regular U f) :=
    MoT.S03S2.meas_add measurable_id measurable_const
  have H := P53.localAC_add ((LocalACBridge_of P U h hh.1).mpr hh)
    (hf.contDiffOn.of_le (by norm_num))
  apply (LocalACBridge_of P U _ (hm.comp hh.1)).mp
  simpa only [Measure.map_map hm hh.1, Function.comp_def] using H

end CriticalFK.P02
