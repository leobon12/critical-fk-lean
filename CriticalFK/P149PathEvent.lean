import CriticalFK.P149CornerLaw
import CriticalFK.P143Main
import CriticalFK.S07DefsConvergence

/-! The path facts hold on the actual coupling sample space. No uncountable
intersection of evaluation events is used. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

theorem L5_5a_of : S07.L5_5a := P143.L5_5a_of L5_1_of

theorem geometric_limit_path_event {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) {P : CornerPath → Prop}
    (hp : ∀ᵐ v ∂cornerLaw z, P v) :
    ∀ᵐ w ∂Q, P (branchPath (limitBranch w)) := by
  obtain ⟨γ, starts, hg, hc⟩ := h.2
  have hm := measurable_branchPath.comp_aemeasurable hc.2.2.1
  apply ae_of_ae_map hm
  change ∀ᵐ v ∂Q.map (fun w => branchPath (limitBranch w)), P v
  rwa [h.1]

theorem geometric_limit_cornerRegular {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) :
    ∀ᵐ w ∂Q, CornerRegular (branchPath (limitBranch w)) := by
  obtain ⟨γ, starts, hg, hc⟩ := h.2
  exact geometric_limit_path_event h (L5_1_of.2 z hg.2.2.2).2.1

theorem geometric_limit_polarity {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) :
    ∀ᵐ w ∂Q, Polarity (branchPath (limitBranch w)) := by
  obtain ⟨γ, starts, hg, hc⟩ := h.2
  exact geometric_limit_path_event h ((L5_5a_of z hg.2.2.2).1.mono fun _ hv => hv.1)

theorem geometric_limit_path_regular {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) :
    ∀ᵐ w ∂Q, CornerRegular (branchPath (limitBranch w)) ∧
      Polarity (branchPath (limitBranch w)) :=
  (geometric_limit_cornerRegular h).and (geometric_limit_polarity h)

end CriticalFK.P149
