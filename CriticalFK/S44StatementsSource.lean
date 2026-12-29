import CriticalFK.S44StatementsContacts

/-! S44, statements 6a: the start of the completed trunk. `Q16_curve` identifies the start of
the trunk with the contour point of the initial lengths only; that this point is the marked source is said here. A file of its own, so
that nothing else has to be compiled again. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07 hiding Side

/-- **Q16, the source**: the completed trunk starts at the marked source, also for random splits (`p.1.1.2` is the source of the marked disk).
Owner P472; users P476 (`Line_trunk`), the coupling (`S48.StepExists`).
from: Q13_trunk, Q13_transport, Q17_clock, Q13_dense: the quantum clock has no initial interval which would erase a first arc of the trunk. -/
def Q16_source : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ,
  (cutReadout 2 p).exploration.geometry.trunk 0 = p.1.1.2

end CriticalFK.S44
