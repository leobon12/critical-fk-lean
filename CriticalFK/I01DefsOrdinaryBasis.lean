import CriticalFK.I01DefsOrdinary

/-! A fixed countable planar basis for the ordinary experiment. The ordinary
window is the plane without 0 and 1, so rational points need no sample-dependent
projection or nearest-point choice; the two rational points 0 and 1 are read as the
base point of the chart. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

abbrev OrdinaryPoint := prototypeChart.1

def ordinaryAnchor (i : ℕ) : OrdinaryPoint :=
  let q := (Encodable.decode (α := ℚ × ℚ) i).getD (0,0)
  if h : (q.1 : ℂ) + Complex.I * (q.2 : ℂ) ∈ prototypeChart.1 then ⟨_, h⟩
  else prototypeChart.2

def ordinaryPatch (i : ℕ) : Set OrdinaryPoint :=
  let balls := (Encodable.decode (α := List RationalBall) i).getD []
  {z | ∃ q ∈ balls,
    dist z.val ((q.1 : ℂ) + Complex.I * (q.2.1 : ℂ)) < (q.2.2 : ℝ)}

/-- Local profile coordinates include both one-sided regularizations. -/
abbrev PassageProfiles := (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞)

def ordinaryProfiles {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (i : ℤ) (ω : Ω) : PassageProfiles :=
  ((x.observations ξ i ω).lowerProfile,(x.observations ξ i ω).upperProfile)

end CriticalFK.I01
