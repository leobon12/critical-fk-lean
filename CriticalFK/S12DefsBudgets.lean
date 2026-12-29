import CriticalFK.S12DefsObservations

/-! Simultaneous path and subpath budget observations, p.110. All costs are
supplied on actual raw witnesses in deterministic units. A common visit vector
is used by the spatial and budget conditions; different existential witnesses
cannot accidentally satisfy incompatible clauses. -/
noncomputable section
open Set
open scoped ENNReal
namespace CriticalFK.S12

def BufferedTest.AcceptsAt {X : Type*} (t : BufferedTest X)
    (p : ℝ → X) (visit : Fin t.ports → ℝ) : Prop :=
  StrictMono visit ∧ (∀ i, visit i ∈ Icc 0 1 ∧ p (visit i) ∈ t.port i) ∧
    p '' Icc 0 1 ⊆ t.confinement ∧
    ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧ p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2

structure BudgetedTest (X : Type*) where
  spatial : BufferedTest X
  budget : ℚ
  subbudgets : List (Fin spatial.ports × Fin spatial.ports × ℚ)

def BudgetedTest.Accepts {X W : Type*} (t : BudgetedTest X)
    (path : W → ℝ → X) (cost : W → ℝ≥0∞)
    (subcost : W → ℝ → ℝ → ℝ≥0∞) (slack : ℚ) (w : W) : Prop :=
  0 < slack ∧ ∃ visit : Fin t.spatial.ports → ℝ,
    t.spatial.AcceptsAt (path w) visit ∧
    cost w < ENNReal.ofReal ((t.budget - slack : ℚ) : ℝ) ∧
    ∀ q ∈ t.subbudgets, q.1 ≤ q.2.1 ∧
      subcost w (visit q.1) (visit q.2.1) < ENNReal.ofReal ((q.2.2 - slack : ℚ) : ℝ)

def jointlyAttainable {X : Type*} {m : ℕ} (W : Fin m → Type*)
    (tests : Fin m → BudgetedTest X) (path : (i : Fin m) → W i → ℝ → X)
    (cost : (i : Fin m) → W i → ℝ≥0∞)
    (subcost : (i : Fin m) → W i → ℝ → ℝ → ℝ≥0∞) (slack : ℚ) : Prop :=
  ∃ w : (i : Fin m) → W i, ∀ i, (tests i).Accepts (path i) (cost i) (subcost i) slack (w i)

example {X : Type*} (t : BufferedTest X) (p : ℝ → X) :
    t.Accepts p ↔ ∃ visit, t.AcceptsAt p visit := Iff.rfl
example {X W : Type*} (t : BudgetedTest X) (p : W → ℝ → X) (c : W → ℝ≥0∞)
    (s : W → ℝ → ℝ → ℝ≥0∞) (w : W) : ¬ t.Accepts p c s 0 w := by
  simp [BudgetedTest.Accepts]

end CriticalFK.S12
