import CriticalFK.S04Statements3

/-! P96. The two statements `S04.U4_2_oscillation` and `S04.L4_3_barrier` with the one
necessary repair: the events which quantify over an uncountable set of raw circle averages are
measurable for the completion of the law, not Borel. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P96
open CriticalFK.S04

/-- U4.2-oscillation, p.36, `MeasurableSet` replaced by `NullMeasurableSet`. -/
def U4_2_oscillation_repaired : Prop :=
  (∀ᵐ h ∂pinnedLaw, Continuous (fun p : ℝ × ℝ => semicircleAverage h p.1 p.2)) ∧
  ∀ A : ℝ, 0 < A → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    (∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ u : ℝ, 0 ≤ u →
      NullMeasurableSet {h | u < oscillation A n x h} pinnedLaw ∧
      pinnedLaw {h | u < oscillation A n x h} ≤ ENNReal.ofReal (C * Real.exp (-c*u^2)) ∧
      gaussianTilt 1 n x {h | u < oscillation A n x h} ≤ ENNReal.ofReal (C * Real.exp (-c*u^2))) ∧
    ∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ s t : ℝ, |s| ≤ A → |t| ≤ A →
      (x + Real.exp (-(n:ℝ))*s) ∈ enlargedInterval →
      (x + Real.exp (-(n:ℝ))*t) ∈ enlargedInterval →
      ∫ h, (semicircleAverage h n (x + Real.exp (-(n:ℝ))*s) -
        semicircleAverage h n (x + Real.exp (-(n:ℝ))*t)) ^ 2 ∂pinnedLaw ≤ C * |s-t| ^ η

/-- L4.3 barrier packet, pp.36–37, `MeasurableSet` replaced by `NullMeasurableSet`. -/
def L4_3_barrier_repaired : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ y : ℝ, 0 ≤ y →
    NullMeasurableSet (barrier y) pinnedLaw ∧
    pinnedLaw (barrier y)ᶜ ≤ ENNReal.ofReal (C * (1+y)^m * Real.exp (-y))

/-- L4.3 with the two repaired packets. -/
def L4_3_repaired : Prop := L4_3_barrier_repaired ∧ U4_2_ballot ∧ U4_2_oscillation_repaired

end CriticalFK.P96
