import CriticalFK.S19DefsTree
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

/-- Closed epsilon box, including boxes touching the unit square boundary. -/
def heatBox (ε : ℝ) (i j : ℤ) : Set ℂ :=
  {z | ε * i ≤ z.re ∧ z.re ≤ ε * (i + 1) ∧
       ε * j ≤ z.im ∧ z.im ≤ ε * (j + 1)}

def coldCount (ε t : ℝ) (h : C(ℂ, ℝ)) : ℕ :=
  let I := Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1)
  ((I ×ˢ I).filter fun ij => ∃ z ∈ heatBox ε ij.1 ij.2,
    h z < -t * Real.log ε⁻¹).card

def wordAt (t : RecursionTree) (a : List ℕ) : Word :=
  match nodeAt a t with | none => [] | some (.node _ w _) => w

abbrev DiskSite {p : ℕ} (d : S03.Disk p) : Type := S08.FillingVertex ⟨p, d⟩

def rootSite {p : ℕ} (d : S03.Disk p) : DiskSite d :=
  match d with
  | .inl _ => ()
  | .inr D => (ST1.vertexGraph (ST1.representative D.2.val).1.val).connectedComponentMk
      (ST1.root D.1)

def tutteDistance {p : ℕ} (d : S03.Disk p) : DiskSite d → DiskSite d → ℕ :=
  match d with
  | .inl _ => fun _ _ => 0
  | .inr D => ST1.graphDistance (ST1.representative D.2.val).1.val

/-- Finite access does not bound travel ALONG ancestral trajectories. -/
def TutteAccess {p : ℕ} (d : S03.Disk p) (t : RecursionTree) (J : ℕ) : Prop :=
  ∃ tip : List ℕ → ℕ → DiskSite d,
    tip [] 0 = rootSite d ∧
    (∀ a, nodeAt a t ≠ none → ∀ i < (wordAt t a).length,
      tutteDistance d (tip a i) (tip a (i + 1)) ≤ J) ∧
    (∀ a i, nodeAt (a ++ [i]) t ≠ none →
      ∃ r ≤ (wordAt t a).length, tutteDistance d (tip (a ++ [i]) 0) (tip a r) ≤ J) ∧
    (∀ v : DiskSite d, ∃ a, nodeAt a t ≠ none ∧
      ∃ r ≤ (wordAt t a).length, tutteDistance d v (tip a r) ≤ J)

/-- Raw mass at a stopped VALID word; invalid words live in an additional
cemetery of the raw experiment, so this is a submeasure. -/
def rawStoppedAtom (p : ℕ) (w : Word) : ℝ≥0∞ :=
  if IsSegment p (segmentBudget p) w then (w.map rawAtom).prod else 0

def generatorTail (z ε : ℝ) : ℝ := limUnder atTop (fun R : ℝ =>
  ∫ v in {v | -(1 / 2 : ℝ) ≤ v ∧ v ≤ R ∧ ε ≤ |v|}, generatorIntegrand z v)

def PerimeterWindow (a b : ℝ) (n p : ℕ) : Prop :=
  0 < p ∧ a * S03.B n ≤ p ∧ (p : ℝ) ≤ b * S03.B n

end CriticalFK.S19
