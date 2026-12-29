import CriticalFK.P11SphereBasic
import MoT.S09B2BA

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11

theorem qArea_shift (γ : ℝ) {U : Window} (h : Fld U) (c : ℝ) :
    MoT.qArea γ (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • MoT.qArea γ h := by
  by_cases hh : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (MoT.areaSeq γ h) μ
  · exact (MoT.S09B2B.area_shift_any (MoT.qArea_eq hh.choose_spec) c).2
  · have hn : ¬ ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (MoT.areaSeq γ (shift h c)) μ := by
      rintro ⟨μ, hμ⟩
      have he := (MoT.S09B2B.area_shift_any (MoT.qArea_eq hμ) (-c)).1
      have hs : shift (shift h c) (-c) = h := by
        ext φ
        simp only [MoT.S03F1.shift_eval]
        ring
      rw [hs] at he
      exact hh ⟨_, he⟩
    simp only [MoT.qArea, dite_eq_right hh, dite_eq_right hn, smul_zero]

theorem planeArea_shift (γ : ℝ) (h : PlaneField) (c : ℝ) :
    MoT.planeArea γ (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • MoT.planeArea γ h := by
  unfold MoT.planeArea
  rw [MoT.S04C3.shift_rest]
  exact qArea_shift γ _ c

end CriticalFK.P11
