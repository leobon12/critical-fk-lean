import CriticalFK.P933Plan
import CriticalFK.P474ListSurvival
import CriticalFK.P471ClockContinuous

/-! A reduction using the earlier target-list statement. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P982
open S05 S07 P933

/-- The original and redirected fixed targets form a compatible pair. -/
def PairCompatible : Prop := S44.R_lists →
  ∀ z ∈ F04.positiveQuadrant, ∀ c a u, 0 < u → u < coordinate a z →
    ∀ᵐ w ∂signedInputLaw z c,
      CompatibleBranches (S44.branchInField w.1 c w.2)
        (S44.branchInField (redirectDisk z a u w) c w.2)

/-- The chosen child's boundary target has not separated at an earlier quantum time. -/
def ForkUnseparated : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c a u, 0 < u → u < coordinate a z →
    ∀ᵐ w ∂signedInputLaw z c, ∀ t,
      Crossing (P474.inputPath c w) a u t → ∀ _D : ForkData z c a u w t,
        ∀ H < t, Unseparated (S44.branchInField w.1 c w.2)
          (redirectDisk z a u w).2 H

theorem Gap3_reduction (ha : PairCompatible) (hb : ForkUnseparated)
    (hl : S44.R_lists) : CriticalFK.P933.Gap3 := by
  intro ht h z hz c a u hu huz
  filter_upwards [ha hl z hz c a u hu huz, hb ht h z hz c a u hu huz]
    with w hw hs
  intro t hc D
  apply ae_of_all
  intro r _ hr
  have hH : (r.toNNReal : ℝ≥0∞) <
      (S44.branchInField w.1 c w.2).exploration.lifetime :=
    (ENNReal.coe_lt_coe.2 hr).trans hc.1.2.1
  exact ((hw rfl rfl r.toNNReal hH (hs t hc D r.toNNReal hr)).1
    r.toNNReal le_rfl).2.symm

end CriticalFK.P982
