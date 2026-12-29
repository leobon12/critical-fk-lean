import CriticalFK.P1917Chart

/-! P1917: the event at the place y inside a wall, as a set of places, fields and profiles (`event`), and its conditional
probability given the fields (`chance`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1917
open I01 P567 P1874

/-- The read at the place y, from fields and profiles. -/
def readAt (y : Place) (F : FieldPair) (v : PassageProfiles) : NearRead :=
  (S16.localFields near (zoomFields y.1 y.2 0 F), moveRead y.1 y.2 (Metric.closedBall 10 4) v)

/-- The event E at y, inside a wall. -/
def event (t : ℝ) (E : Set NearRead) : Set ((Place × FieldPair) × PassageProfiles) :=
  {p | readAt p.1.1 p.1.2 p.2 ∈ E ∧ Good t p.1.1 p.1.2}

variable {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) [IsFiniteMeasure (ordinaryFieldLaw x)]

/-- The conditional probability of the event given the fields. -/
def chance (t : ℝ) (i : ℤ) (E : Set NearRead) (p : Place × FieldPair) : ℝ≥0∞ := profileKernel x ξ i p.2 {v | (p, v) ∈ event t E}

instance (i : ℤ) : IsMarkovKernel (profileKernel x ξ i) := by unfold profileKernel; infer_instance

theorem chance_le (t : ℝ) (i : ℤ) (E : Set NearRead) (p : Place × FieldPair) : chance x ξ t i E p ≤ 1 := prob_le_one

end CriticalFK.P1917
