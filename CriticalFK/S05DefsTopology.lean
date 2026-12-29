import CriticalFK.S05Defs

/-! Finite-horizon J1 neighborhoods of the owned length paths. On the
ambient infinite paths the resulting topology forgets everything after M.
Its Borel sigma-algebra is compared with the stopped evaluation sigma-algebra
by a separate statement. No metrization theorem is used to define it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.S05

/-- One bound `δ < ε` common to all times. A strict bound `< ε` at each time apart
gives sets which are not open for J1, because a càdlàg path need not attain its
supremum. -/
def j1Ball (M : ℝ≥0) (z : LengthPath) (ε : ℝ) : Set LengthPath :=
  {w | ∃ δ < ε, ∃ e : unitInterval ≃o unitInterval,
    (∀ u : unitInterval, |(M : ℝ) * ((e u).val - u.val)| ≤ δ) ∧
    ∀ u : unitInterval,
      dist (z.val (M * ⟨u.val, u.property.1⟩))
        (w.val (M * ⟨(e u).val, (e u).property.1⟩)) ≤ δ}

def j1Topology (M : ℝ≥0) : TopologicalSpace LengthPath :=
  TopologicalSpace.generateFrom {U | ∃ z ε, 0 < ε ∧ U = j1Ball M z ε}

def prefixSigma (M : ℝ≥0) : MeasurableSpace LengthPath :=
  MeasurableSpace.comap (fun z => stoppedPath z M) inferInstance

example (M : ℝ≥0) (z : LengthPath) (ε : ℝ) (hε : 0 < ε) : z ∈ j1Ball M z ε := by
  refine ⟨0, hε, OrderIso.refl _, ?_, ?_⟩
  · intro u
    simp
  · intro u
    simp

end CriticalFK.S05
