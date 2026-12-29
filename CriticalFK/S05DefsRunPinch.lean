import CriticalFK.S05DefsRunOriented

/-! Pinch roots retain an incoming access when the physical boundary is
non-Jordan. Taking the first preimage of the terminal physical point alone
would forget this information. The limit and its landing property are
separate obligations (`PinchAccessSpecification`). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def incomingTimes (d : MarkedD) (g : Geometry) (c : PinchDisk D) : Set ℝ≥0 :=
  {s | s < c.time ∧ parentTrace d g s ≠ c.root ∧
    ∃! q, q ∈ S04.boundaryCircle ∧ c.chart q = parentTrace d g s}

def incomingPrime (d : MarkedD) (g : Geometry) (c : PinchDisk D) : ℂ :=
  limUnder (𝓝[incomingTimes d g c] c.time)
    (fun s => primePreimage c.chart (parentTrace d g s))

def pinchChild (γ : ℝ) (d : MarkedD) (g : Geometry) (c : PinchDisk D) : PinchDisk D :=
  let p := incomingPrime d g c
  { c with
    disk := (c.disk.1, p)
    time := (quantumClock γ d g c.time).toNNReal
    prime := fun q => S04.boundaryLabel c.disk.1.2.2 p
      ((if c.side != c.positive then q else -q) / c.perimeter) }

def pinchRun (γ : ℝ) (d : MarkedD) (g : Geometry) : E :=
  { run γ d g with offspring := fun n => (rawCut γ d g n).map (pinchChild γ d g) }

def pinchExplorationLaw (γ : ℝ) (z : Split) : Measure E :=
  ((J γ z).prod (branchLaw (kappa γ))).map (fun p => pinchRun γ p.1 p.2)

example (γ : ℝ) (d : MarkedD) (g : Geometry) (c : PinchDisk D) :
    (pinchChild γ d g c).root = c.root := rfl
example (γ : ℝ) (d : MarkedD) (g : Geometry) (c : PinchDisk D) :
    (pinchChild γ d g c).disk.2 = incomingPrime d g c := rfl
example (γ : ℝ) (d : MarkedD) (g : Geometry) :
    (pinchRun γ d g).lengths = (run γ d g).lengths := rfl

end CriticalFK.S05
