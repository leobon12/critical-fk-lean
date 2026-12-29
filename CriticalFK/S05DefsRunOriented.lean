import CriticalFK.S05DefsRun

/-! Corrected positive-loop direction
The old definitions remain untouched for audit. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def orientedChild (c : PinchDisk D) : PinchDisk D :=
  { c with
    prime := fun q => S04.boundaryLabel c.disk.1.2.2 c.disk.2
      ((if c.side != c.positive then q else -q) / c.perimeter) }

def orientedRun (γ : ℝ) (d : MarkedD) (g : Geometry) : E :=
  { run γ d g with offspring := fun n => ((run γ d g).offspring n).map orientedChild }

def explorationLaw (γ : ℝ) (z : Split) : Measure E :=
  ((J γ z).prod (branchLaw (kappa γ))).map (fun p => orientedRun γ p.1 p.2)

example (c : PinchDisk D) : (orientedChild c).root = c.root := rfl
example (γ : ℝ) (d : MarkedD) (g : Geometry) :
    (orientedRun γ d g).lengths = (run γ d g).lengths := rfl
example (c : PinchDisk D) (q : ℝ) (hi : c.side = false) (hp : c.positive = true) :
    (orientedChild c).prime q = S04.boundaryLabel c.disk.1.2.2 c.disk.2
      (q / c.perimeter) := by simp [orientedChild, hi, hp]

end CriticalFK.S05
