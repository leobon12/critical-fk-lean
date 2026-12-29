import CriticalFK.S19DefsSpine
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

instance : MeasurableSpace RecursionTree := ⊤
instance : DiscreteMeasurableSpace RecursionTree := ⟨fun _ => trivial⟩

/-- A finite tree's weight is the product of its segment weights at all
existing occurrence addresses; nonexistent addresses have factor one. -/
def treeAtom (p : ℕ) (t : RecursionTree) : ℝ≥0∞ :=
  if t.perimeter = p ∧ BalancedTree segmentBudget t then
    ∏' a : List ℕ, match nodeAt a t with
      | none => 1
      | some (.node q w _) => wordMass q w
  else 0

def treeLaw (p : ℕ) : Measure RecursionTree :=
  Measure.sum (fun t => treeAtom p t • Measure.dirac t)

/-- Canonical cylinder equations, including time zero. -/
def HasSpineCylinders (Q : ℕ → ℕ → ℝ≥0∞) (p : ℕ)
    (μ : Measure (ℕ → ℕ)) : Prop :=
  μ {x | x 0 = p} = 1 ∧ ∀ xs : List ℕ,
    μ {x | x 0 = p ∧ ∀ i : Fin xs.length, x (i.val + 1) = xs[i]} = pathMass Q p xs

/-- Total measure, without assuming existence or normalization. -/
def spineLaw (Q : ℕ → ℕ → ℝ≥0∞) (p : ℕ) : Measure (ℕ → ℕ) :=
  if h : ∃ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ ∧ HasSpineCylinders Q p μ
  then h.choose else 0

def spineVisits (P : ℝ) (k : ℕ) (x : ℕ → ℕ) : ℝ≥0∞ :=
  ∑' j : ℕ, if InPerimeterBand P k (x j) then 1 else 0

def weightedOccupation (P : ℝ) (k : ℕ) (t : RecursionTree) : ℝ≥0∞ :=
  weightedLine meanVolume t (fun a => BeforeCrossing P t a ∧
    InPerimeterBand P k (nodePerimeter t a))

/-- This contract is a conclusion of L10.5, and a hypothesis only in the
separate GENERAL kernel lemma. It is never assumed for the FK kernel. -/
def LogKernelContract (Q : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (∀ p, Q p 0 = 0 ∧ ∑' q : ℕ+, Q p q ≤ 1) ∧
  (∀ p, 0 < p → ∑' q : ℕ+, Q p q < 1) ∧
  Tendsto (fun p => logMoment Q p 0) atTop (𝓝 1) ∧
  Tendsto (fun p => logMoment Q p 1) atTop (𝓝 0) ∧
  ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ c ≤ C ∧ ∀ᶠ p in atTop,
    c ≤ logMoment Q p 2 ∧ logMoment Q p 2 ≤ C ∧
    expMoment Q p α ≤ ENNReal.ofReal C

/-- Exposed volume counts both bases of each ring, never a bridge site. -/
def exposedVolume (w : Word) : ℕ :=
  (w.map fun a => match a with | .bridge _ _ => 0 | .face _ runs => runs.length + runs.sum).sum

def expectedExposed (p : ℕ) : ℝ≥0∞ := ∑' w : Word, wordMass p w * exposedVolume w

def treeExposed (t : RecursionTree) : ℝ≥0∞ :=
  ∑' a : List ℕ, match nodeAt a t with
    | none => 0
    | some (.node _ w _) => (exposedVolume w : ℝ≥0∞)

abbrev skeletonFillings (qs : List ℕ) : Type := (i : Fin qs.length) → S03.Disk qs[i]
def freshFillings (qs : List ℕ) : Measure (skeletonFillings qs) :=
  Measure.pi (fun i : Fin qs.length => S03.criticalDisk qs[i])
abbrev FillingState := Σ qs : List ℕ, skeletonFillings qs
def freshFillingState (qs : List ℕ) : Measure FillingState :=
  (freshFillings qs).map (Sigma.mk qs)
def fillingVolume (s : FillingState) : ℕ :=
  ∑ i : Fin s.1.length, S03.diskVolume (s.2 i)

/-- Actual disk together with independent fair directions, supplied as a
measure on finite coin prefixes (all disk events remain in the first factor).
The data contain no freshness or law assertion. -/
structure DiskRealization (p : ℕ) where
  law : Measure (S03.Disk p × (ℕ → Bool))
  code : S03.Disk p × (ℕ → Bool) → DiskCode
  recursion : S03.Disk p × (ℕ → Bool) → RecursionTree
  fillings : S03.Disk p × (ℕ → Bool) → FillingState

def FairDirections (p : ℕ) (R : DiskRealization p) : Prop :=
  ∀ (A : Set (S03.Disk p)) (n : ℕ) (b : Fin n → Bool),
    R.law {x | x.1 ∈ A ∧ ∀ i : Fin n, x.2 i = b i} =
      S03.criticalDisk p A * (1 / 2 : ℝ≥0∞) ^ n

/-- The geometric coding obligation is explicit, not an identification of
F14's provisional code weights with actual map weights. -/
def RealizesBalancedDisk (p : ℕ) (R : DiskRealization p) : Prop :=
  Measurable R.code ∧ Measurable R.recursion ∧ Measurable R.fillings ∧ FairDirections p R ∧
  (∀ᵐ x ∂ R.law, (R.code x).WellFormed ∧ (R.code x).perimeter = p ∧
    (R.code x).volume = S03.diskVolume x.1 ∧
    (ringSides (R.code x)).length = S03.diskLoops x.1 ∧
    (∀ i : Fin (ringSides (R.code x)).length,
      (ringSides (R.code x))[i] = if x.2 i then .right else .left) ∧
    BalancedTree segmentBudget (R.recursion x) ∧ (R.recursion x).perimeter = p ∧
    (R.fillings x).1 = children p (balancedSegment (R.code x)).word ∧
    exposedVolume (balancedSegment (R.code x)).word + fillingVolume (R.fillings x) =
      S03.diskVolume x.1 ∧ treeExposed (R.recursion x) = S03.diskVolume x.1 ∧
    (∀ a, (codeAt a (R.code x)).map DiskCode.perimeter =
      (nodeAt a (R.recursion x)).map RecursionTree.perimeter) ∧
    (∀ a, (codeAt a (R.code x)).map (fun d => (balancedSegment d).word) =
      (nodeAt a (R.recursion x)).map (fun t => match t with | .node _ w _ => w))) ∧
  R.law.map (fun x => (balancedSegment (R.code x)).word) = wordLaw p ∧
  R.law.map R.recursion = treeLaw p

example : exposedVolume [] = 0 := rfl
example (s : F14.Side) (j : ℕ) : exposedVolume [.bridge s j] = 0 := rfl
example : exposedVolume [.face .left [1, 0, 2]] = 6 := rfl
example (Q : ℕ → ℕ → ℝ≥0∞) (p : ℕ) (μ : Measure (ℕ → ℕ))
    (h : HasSpineCylinders Q p μ) : μ {x | x 0 = p} = 1 := h.1

end CriticalFK.S19
