import IGBlueprint.Bichords

/-! Three level lines at κ = 4. Only curves and the auxiliary Gaussian free
field occur. A level line of height t is the zero line of h - t. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.S46

abbrev Triple := Curve × Curve × Curve

def left (t : Triple) : Curve := t.1
def middle (t : Triple) : Curve := t.2.1
def right (t : Triple) : Curve := t.2.2
def outside (t : Triple) : Curve × Curve := (left t, right t)

def outerWord : Word := ⟨[(0, -1)], [(0, -1)]⟩
def leftWord : Word := Word.adjacent (-1) 1
def rightWord : Word := Word.adjacent 1 (-1)

/-- The unused shore of each word has no effect on its holder law.
In every pocket the actual two forces are (-1;-1). -/
def leftDraw (a : Curve) : Measure Curve := holderDraw 4 leftWord .left (-1) a
def rightDraw (a : Curve) : Measure Curve := holderDraw 4 rightWord .right (-1) a

def middleKernel (xy : Curve × Curve) : Measure Curve :=
  betweenLaw xy.1 xy.2 (adjLaw 4 (-1) (-1))

def middleLeftOf (y : Curve) : Measure Curve :=
  betweenLaw (alongRay .left) y (adjLaw 4 0 (-1))

def middleRightOf (x : Curve) : Measure Curve :=
  betweenLaw x (alongRay .right) (adjLaw 4 (-1) 0)

/-- Read all three curves from one field with boundary values -λ and +λ.
The shifts are the negatives of the heights (-λ,0,+λ). -/
def fieldTriple (h : HField) : Triple :=
  (graphPath 4 leftWord (shift h (lam 4)),
    graphPath 4 .bare h,
    graphPath 4 rightWord (shift h (-lam 4)))

def OneField (ν : Measure Triple) : Prop :=
  HasLawOn (Word.bare.field 4) fieldTriple ν ∧
  PathOf 4 leftWord (Word.bare.field 4) (fun h => shift h (lam 4))
    (fun h => left (fieldTriple h)) ∧
  PathOf 4 .bare (Word.bare.field 4) id (fun h => middle (fieldTriple h)) ∧
  PathOf 4 rightWord (Word.bare.field 4) (fun h => shift h (-lam 4))
    (fun h => right (fieldTriple h))

/-- Clause 3, also used independently in the uniqueness corollary. -/
def MiddleResampling (μ : Measure Triple) : Prop :=
  Given μ outside middle middleKernel

/-- Complete half-plane comparison law. The product in `sides` expresses
conditional independence. The last four fields specify both successive
sampling orders in F3, including conditioning on the third curve. -/
structure TripleSpec (ν : Measure Triple) : Prop where
  probability : IsProbabilityMeasure ν
  oneField : OneField ν
  ordered : ∀ᵐ t ∂ν, halfChord (middle t) ∧
    Pasted (middle t) (left t) .left ∧ Pasted (middle t) (right t) .right ∧
    OrderedPair (left t) (right t)
  middleLaw : HasLawOn ν middle (chordal 4 .bare)
  bichord : Bichord 4 outerWord (ν.map outside)
  middleGivenPair : MiddleResampling ν
  holders : ∀ᵐ a ∂ν.map middle,
    HolderLaw 4 leftWord .left (-1) a (leftDraw a) ∧
    HolderLaw 4 rightWord .right (-1) a (rightDraw a)
  sides : Given ν middle outside (fun a => (leftDraw a).prod (rightDraw a))
  middleGivenRight : Given ν right middle middleLeftOf
  leftGivenMiddleRight : Given ν (fun t => (middle t, right t)) left
    (fun ay => leftDraw ay.1)
  middleGivenLeft : Given ν left middle middleRightOf
  rightGivenLeftMiddle : Given ν (fun t => (left t, middle t)) right
    (fun xa => rightDraw xa.2)

/-- H06, HF1: three lines of one field with neighbouring height gaps λ.
The outer gap is 2λ; only the outer pair is required to be disjoint. -/
def TripleOfLines : Prop := ∃ ν : Measure Triple, TripleSpec ν

/-- H06, F4: bichordal uniqueness plus the middle conditional law
determines the entire triple, and hence its chordal middle marginal.
No probability assumption on μ is needed beyond its bichordal marginal. -/
def MiddleGivenPair : Prop :=
  ∀ ν : Measure Triple, TripleSpec ν → ∀ μ : Measure Triple,
    Bichord 4 outerWord (μ.map outside) → MiddleResampling μ →
      μ = ν ∧ HasLawOn μ middle (chordal 4 .bare)

end CriticalFK.S46
