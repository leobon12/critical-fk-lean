import CriticalFK.P414Rescale
import CriticalFK.P414Vanish
import CriticalFK.I01StatementsCalibration

/-! P414: the same conclusions from the closed form `I01.P11_14` of P11.14, whose unit is the
winding quantile of the actual experiment. -/
noncomputable section
open MeasureTheory Filter
namespace CriticalFK.P414

theorem U11_7e_of_closed (h : CriticalFK.I01.P11_14) (h1 : CriticalFK.S22.U11_7b)
    (h2 : CriticalFK.S22.E11_22) (h3 : CriticalFK.S22.E11_23) : CriticalFK.S22.U11_7e :=
  U11_7e_core I01.b h.1 h.2 h1 h2 h3

/-- The gap `I01.JointRescalingTransfer` is closed: it needs U11.7b only. -/
theorem JointRescalingTransfer_text (h : CriticalFK.S22.U11_7b) :
    ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (u v : ℕ → ℝ) (n : ℕ → ℕ) (c : NNReal), (∀ k, 0 < u k) → (∀ k, 0 < v k) → 0 < c →
      S03.WeakLimit (fun k => S22.finiteJointMeasure (ST4.size (n k))
        (u k)⁻¹.toNNReal) (S22.targetJointMeasure D c) →
      Tendsto (fun k => v k * u k) atTop (nhds (c : ℝ)⁻¹) →
      S03.WeakLimit (fun k => S22.finiteJointMeasure (ST4.size (n k))
        (v k).toNNReal) (S22.targetJointMeasure D 1) :=
  joint_rescaling h

end CriticalFK.P414
