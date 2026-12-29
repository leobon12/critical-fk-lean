import CriticalFK.S05DefsTopology

/-! P101: the repaired J1 topology of a finite horizon. `S05.j1Ball` asks a strict bound at each time; here one
bound below `ε` holds at all times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace CriticalFK.P101
open CriticalFK.S05

/-- An increasing time change moves the times by at most `δ` and the paths differ by at most `δ` along it. -/
def J1Close (M : ℝ≥0) (z w : LengthPath) (δ : ℝ) : Prop :=
  ∃ e : unitInterval ≃o unitInterval,
    (∀ u : unitInterval, |(M : ℝ) * ((e u).val - u.val)| ≤ δ) ∧
    ∀ u : unitInterval,
      dist (z.val (M * ⟨u.val, u.property.1⟩))
        (w.val (M * ⟨(e u).val, (e u).property.1⟩)) ≤ δ

def j1BallFixed (M : ℝ≥0) (z : LengthPath) (ε : ℝ) : Set LengthPath :=
  {w | ∃ δ < ε, J1Close M z w δ}

def j1TopologyFixed (M : ℝ≥0) : TopologicalSpace LengthPath :=
  TopologicalSpace.generateFrom {U | ∃ z ε, 0 < ε ∧ U = j1BallFixed M z ε}

/-- J1/evaluation agreement, pp.40–43: the Borel sigma-algebra of J1 up to time `M` is that of the stopped coordinate paths. -/
def J1SigmaAgreementFixed : Prop :=
  ∀ M : ℝ≥0, @borel LengthPath (j1TopologyFixed M) = prefixSigma M

end CriticalFK.P101
