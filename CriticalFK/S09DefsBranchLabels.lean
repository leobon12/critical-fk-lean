import CriticalFK.S09DefsContours
import CriticalFK.S07DefsBranch

/-! The physical prefix labels of the actual S07 branch. S07 alone owns
contourHeight, DirectLink, Contact and occurrenceImage. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical NNReal
namespace CriticalFK.S09

def branchPoint {D : Type} (b : S07.Branch D) (a : S07.Side) (u : ℝ) : ℂ :=
  if hu : 0 ≤ u ∧ u ≤ S07.contourEnd (S07.branchPath b) a then
    S07.occurrenceImage b ⟨(a, u), hu⟩
  else b.parent.chart b.parent.target

def branchPrefixChoices {D : Type} (b : S07.Branch D)
    (a : S07.Side) (u h : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ r ≤ u ∧ u ≤ S07.contourEnd (S07.branchPath b) a ∧
    S07.contourHeight (S07.branchPath b) a r = h ∧
    ∀ s ∈ Icc r u, h ≤ S07.contourHeight (S07.branchPath b) a s}

/-- Physical B, including pre and post copies and aperture interiors. -/
def B {D : Type} (b : S07.Branch D) (a : S07.Side) (u h : ℝ) : ℂ :=
  branchPoint b a (sSup (branchPrefixChoices b a u h))

abbrev BranchPrefixDomain {D : Type} (b : S07.Branch D) (a : S07.Side) :=
  {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ S07.contourEnd (S07.branchPath b) a ∧
    0 ≤ p.2 ∧ p.2 ≤ S07.contourHeight (S07.branchPath b) a p.1}

def branchPrefixMap {D : Type} (b : S07.Branch D) (a : S07.Side) :
    BranchPrefixDomain b a → ℂ := fun p => B b a p.val.1 p.val.2

/-- `post=false` keeps the left-limit copy, `post=true` the right-limit copy. -/
def stateCoordinate (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) (post : Bool) : ℝ :=
  if post then S07.contourAfter v a t else S07.contourBefore v a t

def stateHeight (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) (post : Bool) : ℝ :=
  if post then S07.sidePath v a t else S07.sideLeft v a t

def Bstate {D : Type} (b : S07.Branch D) (a : S07.Side)
    (t : ℝ≥0) (post : Bool) (h : ℝ) : ℂ :=
  B b a (stateCoordinate (S07.branchPath b) a t post) h

def branchFrontierFiber {D : Type} (b : S07.Branch D)
    (t : ℝ≥0) (post : Bool) (z : ℂ) : Set (S07.Side × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ stateHeight (S07.branchPath b) p.1 t post ∧
    Bstate b p.1 t post p.2 = z}

example (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) :
    stateCoordinate v a t true = S07.contourAfter v a t := rfl

example {D : Type} (b : S07.Branch D) (a : S07.Side) (u : ℝ)
    (hu : ¬ (0 ≤ u ∧ u ≤ S07.contourEnd (S07.branchPath b) a)) :
    branchPoint b a u = b.parent.chart b.parent.target := by simp [branchPoint, hu]

end CriticalFK.S09
