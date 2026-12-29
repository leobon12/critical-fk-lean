import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Completed contours and total backward-prefix labels (pp. 75–76).
The parameter is the contour AFTER jump intervals have been inserted. Its two
endpoints are kept separate; the physical map identifies them when appropriate.
This file does not define S07's contact relation or critical branch. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.S09

abbrev ContourTime := Set.Icc (0 : ℝ) 1

/-- Raw continuous height and physical maps on a completed, cut-open contour.
No exact-contact, positivity, excursion, or stochastic assertion is a field. -/
structure CompletedContour (Y : Type*) [TopologicalSpace Y] where
  height : C(ContourTime, ℝ)
  physical : C(ContourTime, Y)

def contourStart : ContourTime := ⟨0, by simp⟩
def contourEnd : ContourTime := ⟨1, by simp⟩

/-- Earlier height occurrences with no intervening height below the requested
height. This is a prefix query, not a second definition of the contact quotient. -/
def backwardChoices {Y : Type*} [TopologicalSpace Y]
    (c : CompletedContour Y) (v : ContourTime) (h : ℝ) : Set ContourTime :=
  {u | u ≤ v ∧ c.height u = h ∧ ∀ w, u ≤ w → w ≤ v → h ≤ c.height w}

/-- A specified selection rule: last height hit, with the start as junk value.
Existence and the last-hit property are separate obligations. -/
def backwardTime {Y : Type*} [TopologicalSpace Y]
    (c : CompletedContour Y) (v : ContourTime) (h : ℝ) : ContourTime :=
  let r := sSup ((fun u : ContourTime => (u : ℝ)) '' backwardChoices c v h)
  if hr : r ∈ Set.Icc (0 : ℝ) 1 then ⟨r, hr⟩ else contourStart

def boundaryLabel {Y : Type*} [TopologicalSpace Y]
    (c : CompletedContour Y) (v : ContourTime) (h : ℝ) : Y :=
  c.physical (backwardTime c v h)

/-- State-height topology is the subspace topology in the COMPLETED contour.
Ordinary real-time convergence does not collapse pre/post jump copies. -/
abbrev PrefixDomain {Y : Type*} [TopologicalSpace Y] (c : CompletedContour Y) :=
  {p : ContourTime × ℝ // 0 ≤ p.2 ∧ p.2 ≤ c.height p.1}

def prefixMap {Y : Type*} [TopologicalSpace Y] (c : CompletedContour Y) :
    PrefixDomain c → Y := fun p => boundaryLabel c p.val.1 p.val.2

/-- Both sides have their own completed coordinate at a frontier. -/
structure FrontierState where
  coordinate : Bool → ContourTime

def frontierLabels {Y : Type*} [TopologicalSpace Y]
    (c : Bool → CompletedContour Y) (v : FrontierState) (z : Y) : Set (Bool × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ (c p.1).height (v.coordinate p.1) ∧
    boundaryLabel (c p.1) (v.coordinate p.1) p.2 = z}

/-- The constant contour is a compiled witness, including at zero height. -/
def constantContour {Y : Type*} [TopologicalSpace Y] (z : Y) : CompletedContour Y :=
  ⟨ContinuousMap.const _ 0, ContinuousMap.const _ z⟩

@[simp] theorem boundaryLabel_constant {Y : Type*} [TopologicalSpace Y]
    (z : Y) (v : ContourTime) (h : ℝ) :
    boundaryLabel (constantContour z) v h = z := rfl

theorem backwardChoices_top {Y : Type*} [TopologicalSpace Y]
    (c : CompletedContour Y) (v : ContourTime) :
    v ∈ backwardChoices c v (c.height v) := by
  refine ⟨le_rfl, rfl, ?_⟩
  intro w hvw hwv
  simpa only [le_antisymm hvw hwv] using (le_refl (c.height w))

end CriticalFK.S09
