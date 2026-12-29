import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Abstract words, with occurrence multiplicities retained. No disk-law or
continuum-coupling assertion is built into these definitions. -/
namespace CriticalFK.F14

inductive Side where
  | left | right
  deriving DecidableEq, Repr

def Side.other : Side → Side
  | .left => .right
  | .right => .left

/-- A ring is recorded by its inner run lengths, one per outer base. Empty
run lists are excluded by `Step.Valid`; zero inner perimeter is allowed. -/
inductive Step where
  | bridge (side : Side) (detached : ℕ)
  | face (side : Side) (runs : List ℕ)
  deriving DecidableEq, Repr

def Step.child : Step → ℕ
  | .bridge _ j => j
  | .face _ runs => runs.sum

def Step.side : Step → Side
  | .bridge s _ | .face s _ => s

def Step.increment : Step → ℤ
  | .bridge _ j => -(j : ℤ) - 2
  | .face _ runs => (runs.length : ℤ) - 2

def Step.next (s : ℕ) : Step → ℕ
  | .bridge _ j => s - j - 2
  | .face _ runs => s + runs.length - 2

/-- Definition 10.2: keep the larger bridge component; use left on ties. -/
def Step.Valid (s : ℕ) : Step → Prop
  | .bridge side j => j + 2 ≤ s ∧ j ≤ s - j - 2 ∧
      (j = s - j - 2 → side = .left)
  | .face _ runs => 0 < runs.length ∧ 2 ≤ s + runs.length

instance (s : ℕ) (a : Step) : Decidable (a.Valid s) := by
  cases a <;> simp only [Step.Valid] <;> infer_instance

abbrev Word := List Step

def endPerimeter : ℕ → Word → ℕ
  | s, [] => s
  | s, a :: w => endPerimeter (a.next s) w

/-- Includes every detached disk and the final unexamined disk, including zeros. -/
def children : ℕ → Word → List ℕ
  | s, [] => [s]
  | s, a :: w => a.child :: children (a.next s) w

def ValidWord : ℕ → Word → Prop
  | _, [] => True
  | s, a :: w => a.Valid s ∧ ValidWord (a.next s) w

/-- Integer form of the closed band [p/2, 2p]. -/
def InBand (p s : ℕ) : Prop := p ≤ 2 * s ∧ s ≤ 2 * p

instance (p s : ℕ) : Decidable (InBand p s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The stopping test is performed before each new step. The step causing
exit is part of the word. Invalid raw steps are not balanced words. -/
def IsSegmentFrom (p : ℕ) : ℕ → ℕ → Word → Prop
  | 0, _, w => w = []
  | _ + 1, s, [] => ¬ InBand p s
  | t + 1, s, a :: w => InBand p s ∧ a.Valid s ∧
      IsSegmentFrom p t (a.next s) w

noncomputable def timeUnit (p : ℕ) : ℝ :=
  (Real.pi ^ 2 / 2) * (p : ℝ) / Real.log p

/-- At p=1 the real-log convention gives budget one, an allowed bounded-p
choice in Definition 10.2. At p=0 there is no segment. -/
noncomputable def segmentBudget (p : ℕ) : ℕ := max 1 ⌊timeUnit p⌋₊

def IsSegment (p budget : ℕ) (w : Word) : Prop :=
  0 < p ∧ 0 < budget ∧ IsSegmentFrom p budget p w

/-- Finite recursion records. Positivity and the child list are checked by
`BalancedTree`; occurrence multiplicities are never discarded. -/
inductive RecursionTree where
  | node (perimeter : ℕ) (word : Word) (branches : List RecursionTree)

def RecursionTree.perimeter : RecursionTree → ℕ
  | .node p _ _ => p

inductive BalancedTree (budget : ℕ → ℕ) : RecursionTree → Prop where
  | singleton : BalancedTree budget (.node 0 [] [])
  | node {p : ℕ} {w : Word} {ts : List RecursionTree}
      (segment : IsSegment p (budget p) w)
      (perimeters : ts.map RecursionTree.perimeter =
        (children p w).filter (0 < ·))
      (branches : ∀ t ∈ ts, BalancedTree budget t) :
      BalancedTree budget (.node p w ts)

/-- The additive one-step expression in the telescope on page 174. -/
def driftSum (F : ℕ → ℝ) : ℕ → Word → ℝ
  | _, [] => 0
  | s, a :: w => F (a.next s) + F a.child - F s + driftSum F (a.next s) w

def rawWeight (r : Step → ℝ) (w : Word) : ℝ := (w.map r).prod

/-- The unrestricted product of one-step h-transform weights. Admissibility
is a separate indicator; it must not be mistaken for a normalization theorem. -/
noncomputable def transformedWeight (r : Step → ℝ) (f : ℕ → ℝ) : ℕ → Word → ℝ
  | _, [] => 1
  | s, a :: w => (r a * (f (a.next s) / f s)) *
      transformedWeight r f (a.next s) w

/-- Increment weights in (5.1), pulled back after forgetting the ring mark.
This is NOT a mass function on the full marked alphabet; use
`markedRawWeight` when summing over run vectors. -/
noncomputable def rawIncrementWeight (c : ℝ) (f g : ℕ → ℝ) : Step → ℝ
  | .bridge _ j => c⁻¹ ^ 2 * f j
  | .face _ runs => c⁻¹ ^ 2 * g runs.length / 2

/-- A prefix occurrence, indexed from target to tip on either side. -/
structure Occurrence where
  side : Side
  height : ℕ
  deriving DecidableEq, Repr

def Occurrence.Valid (L R : ℕ) (o : Occurrence) : Prop :=
  o.height ≤ match o.side with | .left => L | .right => R

/-- Exact bridge rule of page 71, used on pages 76--78. `none` means the
occurrence lies in the detached disk. The retained bridge end switches sides. -/
def bridgeTrack (L R j : ℕ) (o : Occurrence) : Option Occurrence :=
  match o.side with
  | .right => some o
  | .left => if o.height ≤ L - j - 2 then some o
      else if o.height = L - j - 1 then some ⟨.right, R⟩ else none

/-- This concrete disjoint union is the inverse bridge operation. Repeated
boundary occurrences within either summand need not have distinct labels. -/
abbrev BridgeVertices (Retained Detached : Type*) := Sum Retained Detached

noncomputable def volumeKernel (V : ℕ → ℝ) (offspring : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ :=
  V q / V p * offspring p q

/-- The q=0 convention is explicit, rather than relying on `log 0 = 0`. -/
noncomputable def ratioMoment (p q : ℕ) (z : ℝ) (order : ℕ) : ℝ :=
  if q = 0 then 0 else ((q : ℝ) / p) ^ z *
    (Real.log ((q : ℝ) / p)) ^ order

end CriticalFK.F14
