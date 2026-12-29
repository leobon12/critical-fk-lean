import CriticalFK.S04Statements6

/-! P88: auxiliary definitions for the proof of U4.3-intrinsic-version. The measure read in
one disk chart is replaced by zero when it is not finite; for finite readings the
common value of almost all readings is a Borel function of the field. The set
`S04.intrinsicGood` is the good set below, cut with the fields almost all of whose readings
are finite (`P88Fields`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

/-- `diskChartBoundary`, zero where it is not a finite measure. -/
def chartFinite (γ : ℝ) (h : S04.DiskField) : Measure ℂ := (finiteVersion (diskChartBoundary γ h) : Measure ℂ)

/-- The finite reading of the boundary measure in the chart `g`, carried back. -/
def reading (γ : ℝ) (g : DiskAut) (h : S04.DiskField) : Measure ℂ :=
  (chartFinite γ (autField γ g h)).map (autMap g)

def essential (γ : ℝ) : Set S04.DiskField :=
  {h | ∃ ν : Measure ℂ, automorphismLaw.map (fun g => reading γ g h) = Measure.dirac ν}

/-- The common value of almost all readings. -/
def intrinsic (γ : ℝ) (h : S04.DiskField) : Measure ℂ :=
  if H : ∃ ν : Measure ℂ, automorphismLaw.map (fun g => reading γ g h) = Measure.dirac ν then H.choose else 0

def good (γ : ℝ) : Set S04.DiskField :=
  {h | h ∈ essential γ ∧ IsFiniteMeasure (intrinsic γ h) ∧ intrinsic γ h boundaryCircleᶜ = 0}

end CriticalFK.P88
