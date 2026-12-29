import CriticalFK.I01StatementsCalibration
import CriticalFK.I01TopMetric

/-! Logical assembly through the whole-sequence calibration. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace CriticalFK.I01

theorem b_diverges_of (hu : PerimeterUnits) (hg : E9_13_actual)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    Tendsto b atTop atTop := by
  have hB := hu.2.2.2.2.2.2.1.comp (tendsto_add_atTop_nat 1)
  exact (hg ξ D hD).2.comp hB

theorem U11_7d_of (hu : PerimeterUnits) (hg : E9_13_actual)
    (hj : P11_14) (hi : U11_7g) (hs : CommonSubsequenceLimit) : U11_7d := by
  intro ξ D hD
  apply hs ℝ (S22.finiteCalibration D) 0
  intro s hs'
  obtain ⟨r, c, hr, hc, hw⟩ := hj.2 ξ D hD s hs'.tendsto_atTop
  refine ⟨r, hr, ?_⟩
  have hcal := hi ξ D hD b (s ∘ r) c b_pos
    (hs'.comp hr).tendsto_atTop hc hw
  have hdiv := (b_diverges_of hu hg ξ D hD).comp (hs'.comp hr).tendsto_atTop
  simpa only [Function.comp_apply, mul_div_cancel_right₀ _ (ne_of_gt (b_pos _))]
    using hcal.div_atTop hdiv

theorem U11_7e_of (hj : P11_14) (hi : U11_7g) (hr : E11_23)
    (hm : U11_7b) (hscale : JointRescalingTransfer)
    (hs : CommonSubsequenceLimit) : U11_7e := by
  intro ξ D hD
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change IsFiniteMeasure (S22.finiteJointMeasure
      (ST4.size n) (S22.finiteCalibration D n).toNNReal)
    haveI : IsProbabilityMeasure (S22.finiteJointMeasure
        (ST4.size n) (S22.finiteCalibration D n).toNNReal) :=
      (hm.2.1 (ST4.size n) (S22.finiteCalibration D n).toNNReal).2
    infer_instance
  · haveI : IsProbabilityMeasure (S22.targetJointMeasure D 1) :=
      ((hm.2.2 ξ D hD).2.2.2.2 1).2
    infer_instance
  · intro f
    apply hs ℝ (fun n => ∫ x, f x ∂S22.finiteJointMeasure (ST4.size n)
      (S22.finiteCalibration D n).toNNReal) _
    intro s hs'
    obtain ⟨r, c, hr', hc, hw⟩ := hj.2 ξ D hD s hs'.tendsto_atTop
    refine ⟨r, hr', ?_⟩
    have hcal := hi ξ D hD b (s ∘ r) c b_pos
      (hs'.comp hr').tendsto_atTop hc hw
    exact (hscale ξ D hD (fun k => b (s (r k)))
      (fun k => S22.finiteCalibration D (s (r k))) (s ∘ r) c
      (fun _ => b_pos _) (fun _ => (hr ξ D hD).1 _) hc hw hcal).2.2 f

end CriticalFK.I01
