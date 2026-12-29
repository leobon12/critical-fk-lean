import CriticalFK.F14DiskDefinitions
import CriticalFK.F14Measurable
import CriticalFK.S03DefsDisks
import CriticalFK.S08DefsPeeling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! S19: balanced words use F14's occurrence alphabet, clock and larger-child
rule. The full discrete sigma algebras are imported from F14Measurable.
All measures below are total; finiteness and normalization are separate goals. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

/-- The balanced segment, including zero-perimeter attachments (p.173). -/
abbrev balancedSegment (d : DiskCode) := runSegment d.perimeter (segmentBudget d.perimeter) d

/-- Only positive-perimeter children generate further segments. -/
def recursiveChildren (d : DiskCode) : List DiskCode :=
  (balancedSegment d).fillings.filter (fun e => 0 < e.perimeter)

/-- Follow the SAME deterministic segment children at every address. -/
def codeAt : List ℕ → DiskCode → Option DiskCode
  | [], d => some d
  | i :: a, d => ((recursiveChildren d)[i]?).bind (codeAt a)

/-- One fair direction for each revealed physical ring, in fixed preorder. -/
def ringSides : DiskCode → List Side
  | .point => []
  | .bridge a b => ringSides a ++ ringSides b
  | .ring _ side _ inner outer => side :: (ringSides inner ++ ringSides outer)

/-- Actual map volume, not the unproved F14 code/map identification. -/
def meanVolume (p : ℕ) : ℝ≥0∞ :=
  ∫⁻ d, (S03.diskVolume d : ℝ≥0∞) ∂ S03.criticalDisk p

def V (p : ℕ) : ℝ := (meanVolume p).toReal

/-- Marked (5.1) atom; each ring run vector retains its own mass. -/
abbrev rawAtom (a : Step) : ℝ≥0∞ := ENNReal.ofReal (S08.markedWeight a)

def stepAtom (s : ℕ) (a : Step) : ℝ≥0∞ :=
  if 0 < s ∧ a.Valid s then rawAtom a * ENNReal.ofReal (S03.f (a.next s) / S03.f s)
  else 0

/-- Stop at the first exit, at absorption, or at the deterministic horizon.
Invalid raw steps have zero balanced mass. -/
def stoppedAtom (p : ℕ) : ℕ → ℕ → Word → ℝ≥0∞
  | 0, _, w => if w = [] then 1 else 0
  | t + 1, s, w => if s = 0 ∨ ¬ InBand p s then if w = [] then 1 else 0
      else match w with
        | [] => 0
        | a :: tail => stepAtom s a * stoppedAtom p t (a.next s) tail

def wordMass (p : ℕ) (w : Word) : ℝ≥0∞ := stoppedAtom p (segmentBudget p) p w
def wordLaw (p : ℕ) : Measure Word := Measure.sum (fun w => wordMass p w • Measure.dirac w)

def meanChildren (p q : ℕ) : ℝ≥0∞ :=
  ∑' w : Word, wordMass p w * ((children p w).count q : ℕ)

/-- Exact, unrenormalized volume bias; zero is the cemetery state. -/
def K (p q : ℕ) : ℝ≥0∞ :=
  if 0 < p ∧ 0 < q then meanVolume q / meanVolume p * meanChildren p q else 0

/-- Cemetery completion is total even before substochasticity is proved. -/
def killedTransition (K₀ : ℕ → ℕ → ℝ≥0∞) (p q : ℕ) : ℝ≥0∞ :=
  if p = 0 then if q = 0 then 1 else 0
  else if q = 0 then 1 - ∑' r : ℕ+, K₀ p r else K₀ p q

/-- Stop above a real barrier by sending all crossing mass to zero. -/
def upperTransition (K₀ : ℕ → ℕ → ℝ≥0∞) (P : ℝ) (p q : ℕ) : ℝ≥0∞ :=
  if q = 0 then killedTransition K₀ p 0 +
    ∑' r : ℕ+, if P < (r : ℝ) then killedTransition K₀ p r else 0
  else if (q : ℝ) ≤ P then killedTransition K₀ p q else 0

/-- Finite path probabilities suffice for occupation and stopping lines. -/
def pathMass (Q : ℕ → ℕ → ℝ≥0∞) : ℕ → List ℕ → ℝ≥0∞
  | _, [] => 1
  | p, q :: qs => Q p q * pathMass Q q qs

/-- No logarithm is evaluated at the cemetery. -/
def logMoment (K₀ : ℕ → ℕ → ℝ≥0∞) (p j : ℕ) : ℝ :=
  ∑' q : ℕ+, (K₀ p q).toReal * Real.log ((q : ℝ) / p) ^ j

def expMoment (K₀ : ℕ → ℕ → ℝ≥0∞) (p : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ∑' q : ℕ+, K₀ p q * ENNReal.ofReal (Real.exp (α * |Real.log ((q : ℝ) / p)|))

def tiltNormalizer (K₀ : ℕ → ℕ → ℝ≥0∞) (θ : ℝ) (p : ℕ) : ℝ≥0∞ :=
  ∑' q : ℕ+, K₀ p q * ENNReal.ofReal (((q : ℝ) / p) ^ θ)

def tiltedKernel (K₀ : ℕ → ℕ → ℝ≥0∞) (θ : ℝ) (p q : ℕ) : ℝ≥0∞ :=
  if q = 0 then 0 else
    K₀ p q * ENNReal.ofReal (((q : ℝ) / p) ^ θ) / tiltNormalizer K₀ θ p

/-- Open lower and closed upper endpoints fix the integer-band convention. -/
def InPerimeterBand (P : ℝ) (k p : ℕ) : Prop :=
  0 < p ∧ P * Real.exp (-(k + 1 : ℝ)) < p ∧ (p : ℝ) ≤ P * Real.exp (-(k : ℝ))

/-- Addresses are child occurrences, so equal-perimeter siblings stay distinct. -/
def nodeAt : List ℕ → RecursionTree → Option RecursionTree
  | [], t => some t
  | i :: a, .node _ _ ts => (ts[i]?).bind (nodeAt a)

def nodePerimeter (t : RecursionTree) (a : List ℕ) : ℕ :=
  ((nodeAt a t).map RecursionTree.perimeter).getD 0

def BeforeCrossing (P : ℝ) (t : RecursionTree) (a : List ℕ) : Prop :=
  nodeAt a t ≠ none ∧ ∀ i ≤ a.length, (nodePerimeter t (a.take i) : ℝ) ≤ P

def FirstCrossing (P : ℝ) (t : RecursionTree) (a : List ℕ) : Prop :=
  nodeAt a t ≠ none ∧ P < (nodePerimeter t a : ℝ) ∧
    ∀ i < a.length, (nodePerimeter t (a.take i) : ℝ) ≤ P

def bandVisits (P : ℝ) (k : ℕ) (t : RecursionTree) (a : List ℕ) : ℕ :=
  ((List.range (a.length + 1)).filter
    (fun i => InPerimeterBand P k (nodePerimeter t (a.take i)))).length

def bandCount (P : ℝ) (k : ℕ) (t : RecursionTree) : ℝ≥0∞ :=
  ∑' a : List ℕ, if BeforeCrossing P t a ∧ InPerimeterBand P k (nodePerimeter t a)
    then 1 else 0

def FirstBandVisit (P : ℝ) (k m : ℕ) (t : RecursionTree) (a : List ℕ) : Prop :=
  BeforeCrossing P t a ∧ InPerimeterBand P k (nodePerimeter t a) ∧
    bandVisits P k t a = m

def weightedLine (W : ℕ → ℝ≥0∞) (t : RecursionTree)
    (A : List ℕ → Prop) : ℝ≥0∞ :=
  ∑' a : List ℕ, if A a then W (nodePerimeter t a) else 0

def powerSum (p : ℕ) (w : Word) (z : ℝ) (j : ℕ) : ℝ :=
  ((children p w).map (fun q => ratioMoment p q z j)).sum

def expectedPower (p : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  ∑' w : Word, (wordMass p w).toReal * powerSum p w z j

def generatorIntegrand (z v : ℝ) : ℝ :=
  ((1 + v) ^ z - 1 + |v| ^ z) / ((1 + v) ^ 2 * v ^ 2)

/-- First take the tail limit, then symmetric deletion at zero. `limUnder`
is total; existence and the C² assertion are NOT fields of this definition. -/
def generator (z : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε =>
    limUnder atTop (fun R : ℝ =>
      ∫ v in {v | -(1 / 2 : ℝ) ≤ v ∧ v ≤ R ∧ ε ≤ |v|}, generatorIntegrand z v))

def oneStepGenerator (s : ℕ) (z : ℝ) : ℝ :=
  timeUnit s * ∑' a : Step, (stepAtom s a).toReal *
    (ratioMoment s (a.next s) z 0 + ratioMoment s a.child z 0 - 1)

example : recursiveChildren .point = [] := by
  simp [recursiveChildren, balancedSegment, runSegment, segmentBudget, timeUnit,
    DiskCode.perimeter, InBand]

example (K₀ : ℕ → ℕ → ℝ≥0∞) : killedTransition K₀ 0 0 = 1 := by
  simp [killedTransition]

example (Q : ℕ → ℕ → ℝ≥0∞) (p : ℕ) : pathMass Q p [] = 1 := rfl
example (t : RecursionTree) : nodeAt [] t = some t := rfl
example (P : ℝ) (k : ℕ) : ¬ InPerimeterBand P k 0 := by simp [InPerimeterBand]
example (p : ℕ) (z : ℝ) : powerSum p [] z 0 = ratioMoment p p z 0 := by
  simp [powerSum, children]

end CriticalFK.S19
