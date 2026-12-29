import CriticalFK.S02StatementsMetric
import Mathlib.MeasureTheory.Constructions.Pi

/-! The selected raw ST2 rule has a universal reference-law specification.
This proof uses the named L2.10 contract, not the open theorem in ST2Metric. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03

theorem localMetric_DGLocalRule (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (U : Window) :
    ST2.DGLocalRule D U (fun h xy => S02.localMetric ξ D U h xy) := by
  have hM := (h10.2 ξ D hD).1
  constructor
  · exact measurable_pi_iff.mpr fun xy =>
      (ContinuousMap.measurable_eval xy).comp (hM.measurable U)
  · intro Ω _ P _ h hh
    filter_upwards [hM.reference P h hh U] with ω hω
    exact funext fun xy => (hω xy.1 xy.2).symm

theorem dgLocal_rule (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (U : Window) : ST2.DGLocalRule D U (ST2.dgLocal D U) :=
  Classical.epsilon_spec ⟨_, localMetric_DGLocalRule h10 ξ D hD U⟩

theorem dgLocal_eq_localMetric_reference (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) (U : Window) :
    ∀ᵐ ω ∂P, ST2.dgLocal D U (LQGMetric.restrictTo U (h ω)) =
      fun xy => S02.localMetric ξ D U (LQGMetric.restrictTo U (h ω)) xy := by
  filter_upwards [(dgLocal_rule h10 ξ D hD U).2 P h hh,
    (localMetric_DGLocalRule h10 ξ D hD U).2 P h hh] with ω h₁ h₂
  exact h₁.symm.trans h₂

end CriticalFK.P03
