import CriticalFK.I01StatementsObservations
import CriticalFK.I01StatementsFinite
import CriticalFK.P30EL

/-! P535: assembling countable Borel readings and their strict budget queries. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P535

/-- Strict rational budgets add no measurability obligation to a Borel array. -/
theorem D7_3_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → ℕ → ℝ≥0∞} (hv : ∀ q, Measurable fun ω => v ω q) :
    S12.D7_3 v := by
  refine ⟨measurable_pi_iff.mpr hv, fun q c ε => ?_⟩
  by_cases hε : 0 < ε
  · simpa only [S12.budgetReadout, hε, true_and] using
      (measurableSet_lt (hv q) measurable_const)
  · simp only [S12.budgetReadout, hε, false_and, Set.ofPred_false,
      MeasurableSet.empty]

/-- The observation half of D7.3, with precisely its named upstream input. -/
theorem observation_D7_3 (h : I01.ObservationMeasurability)
    (Ω : Type) [MeasurableSpace Ω] (x : I01.SpatialData Ω)
    (hx : ∀ j, Measurable (x.finite j)) (T : ℕ → ℝ) (j : ℕ) :
    S12.D7_3 (fun ω q => (I01.observationArray x T ω).value j q.unpair.1 q.unpair.2) :=
  D7_3_of_measurable fun q => h Ω x hx T j q.unpair.1 q.unpair.2

/-- Separate the finite budget predicate from the countable product operation. -/
theorem budget_D7_3 {Ω : Type} [MeasurableSpace Ω] (x : I01.SpatialData Ω)
    (hx : ∀ j, Measurable (x.finite j)) (T : ℕ → ℝ) (j : ℕ)
    (h : ∀ k (T : ℝ) q r,
      MeasurableSet {s : I01.FiniteSample k | I01.jointBudget s T (I01.multiBudgetCode q) r}) :
    S12.D7_3 (fun ω q => I01.jointBudgetValue (x.finite j ω) (T (x.index j))
      q.unpair.1 q.unpair.2) := by
  apply D7_3_of_measurable
  intro q
  exact (Measurable.ite (h _ _ _ _) measurable_const measurable_const).comp (hx j)

end CriticalFK.P535
