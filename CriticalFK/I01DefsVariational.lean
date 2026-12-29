import CriticalFK.I01DefsObservations
import CriticalFK.S12DefsBudgets
import CriticalFK.S15DefsCharts
import CriticalFK.S15DefsBackground
import IGBlueprint.Lib.N29_8PlaneMeasRel

/-! Simultaneous budgets and all-curve variational observations. The finite
conformal sphere is a coordinate presentation of the original flag surface;
the comparison homeomorphism is used only in the spatial tests. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.I01

abbrev BudgetCode := TestCode × ℚ × List (ℕ × ℕ × ℚ)
abbrev MultiBudgetCode := List BudgetCode

def budgetTest (c : BudgetCode) (k : ℕ) : S12.BudgetedTest ST1.Sphere where
  spatial := bufferedTest c.1 k
  budget := c.2.1
  subbudgets := c.2.2.filterMap fun q =>
    if h : q.1 < c.1.1.length ∧ q.2.1 < c.1.1.length then
      some (⟨q.1, h.1⟩, ⟨q.2.1, h.2⟩, q.2.2) else none

def multiBudgetCode (q : ℕ) : MultiBudgetCode :=
  (Encodable.decode (α := MultiBudgetCode) q).getD []

/-- Charge every original edge that meets the tested parameter interval.
The two visit times are the very ones used in the spatial subpath test. -/
def subpathCost (w : WalkCode) (T u v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((⌈v * w.steps.length⌉₊ - ⌊u * w.steps.length⌋₊ : ℕ) : ℝ) / T)

def jointBudget {k : ℕ} (x : FiniteSample k) (T : ℝ)
    (c : MultiBudgetCode) (r : ℕ) : Prop :=
  ∃ w : Fin c.length → WalkCode,
    ∀ i, (w i).Valid x ∧ (budgetTest (c.get i) r).Accepts
      (walkPoint x) (fun w => ENNReal.ofReal ((w.steps.length : ℝ) / T))
      (fun w => subpathCost w T) (1 / ((r : ℚ) + 1)) (w i)

def jointBudgetValue {k : ℕ} (x : FiniteSample k) (T : ℝ) (q r : ℕ) : ℝ≥0∞ :=
  if jointBudget x T (multiBudgetCode q) r then 1 else 0

/-- The same numerical observation in comparison coordinates. -/
def placedCurve {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (ω : Ω) (j : ℕ) (γ : S15.Curve ST1.Sphere) : S15.Curve ST1.Sphere :=
  (⟨(x.coordinate ω j).symm, (x.coordinate ω j).symm.continuous⟩ :
    C(ST1.Sphere, ST1.Sphere)).comp γ

def variationalArray {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (ω : Ω) : S12.VariationalArray (fun _ : ℕ => ST1.Sphere) where
  area _ := S15.roundArea
  family j q r := {γ | (tests q r).Accepts (S12.curveRead (placedCurve x ω j γ))}

def variationalLimit {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (ω : Ω) (q r : ℕ) : ℝ≥0∞ :=
  liminf (fun j => (variationalArray x ω).value j q r) atTop

def jointBudgetLimit {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (T : ℕ → ℝ) (ω : Ω) (q r : ℕ) : ℝ≥0∞ :=
  liminf (fun j => jointBudgetValue (x.finite j ω) (T (x.index j)) q r) atTop

/-- Compactified coordinates, with no density estimate or EL identification
in the extraction predicate. Those remain conclusions of Section 8. -/
def HasVariationalLimits {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (T : ℕ → ℝ) : Prop :=
  (∀ j q r, Measurable (fun ω => (variationalArray x ω).value j q r)) ∧
  (∀ j q r, Measurable (fun ω => jointBudgetValue (x.finite j ω) (T (x.index j)) q r)) ∧
  ∀ᵐ ω ∂x.law, ∀ q r,
    Tendsto (fun j => (variationalArray x ω).value j q r) atTop
      (𝓝 (variationalLimit x ω q r)) ∧
    Tendsto (fun j => jointBudgetValue (x.finite j ω) (T (x.index j)) q r) atTop
      (𝓝 (jointBudgetLimit x T ω q r))

theorem jointBudget_empty {k : ℕ} (x : FiniteSample k) (T : ℝ) (r : ℕ) :
    jointBudget x T [] r := ⟨fun i => i.elim0, fun i => i.elim0⟩

end CriticalFK.I01
