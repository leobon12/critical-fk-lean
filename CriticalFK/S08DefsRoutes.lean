import CriticalFK.S08DefsLocalLimits
import CriticalFK.S07DefsContinuations

/-! Exact target redirection at a bridge. Discrete labels are ordinary-slot
indices. The same prefix is reused, including the orientation of every ring.
The two child side lengths lose one endpoint slot each. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open F14

def redirectStart (b : SideLengths) (a : Side) (h : ℕ) : SideLengths :=
  (b.set a (b.get a - h - 1)).set a.other (b.get a.other + h + 1)

def forkLengths (b : SideLengths) (a : Side) (j h : ℕ) : Option SideLengths :=
  if j + 2 ≤ b.get a ∧ b.get a - j < h ∧ h < b.get a then
    some ((b.set a (b.get a - h - 1)).set a.other (h - (b.get a - j) - 1))
  else none

def crossingIndex (b : SideLengths) (w : PeelingSequence) (a : Side) (h : ℕ) : Option ℕ :=
  if H : ∃ i, ∃ before after step, beforeLengths b w i = some before ∧
      w i = some step ∧ lengthStep before step = some after ∧ after.get a ≤ h
  then some (Nat.find H) else none

/-- The alternative branch swallows the main target component, of perimeter
S-j-2, on the OPPOSITE side. All constants here are discrete slot constants. -/
def forkData (b : SideLengths) (w : PeelingSequence) (a : Side) (h : ℕ) :
    Option (ℕ × SideLengths × Step) := do
  let i ← crossingIndex b w a h
  let before ← beforeLengths b w i
  let step ← w i
  match step with
  | .bridge side j =>
    if side = a then do
      let child ← forkLengths before a j h
      some (i, child, .bridge a.other (before.perimeter - j - 2))
    else none
  | .face _ _ => none

def redirectSequence (b : SideLengths) (w child : PeelingSequence) (a : Side) (h : ℕ) :
    PeelingSequence := fun j =>
  match crossingIndex b w a h with
  | none => w j
  | some i => if j < i then w j else
      match forkData b w a h with
      | none => none
      | some f => if j = i then some f.2.2 else child (j - i - 1)

def discreteTwoTargetLaw (b : SideLengths) (a : Side) (h : ℕ) :
    Measure (PeelingSequence × PeelingSequence) :=
  (peelingSequenceLaw b).bind fun w =>
    let Q : Measure PeelingSequence := match forkData b w a h with
      | none => Measure.dirac (fun _ => none)
      | some f => peelingSequenceLaw f.2.1
    Q.map (fun child => (w, redirectSequence b w child a h))

def redirectSplit (z : ℝ × ℝ) (a : Side) (u : ℝ) : ℝ × ℝ :=
  match a with | .left => (z.1 - u, z.2 + u) | .right => (z.1 + u, z.2 - u)

def forkSplit (v : S07.CornerPath) (a : Side) (u : ℝ) : ℝ × ℝ :=
  let t := (swallowingTime v (continuumSide a) u).toNNReal
  let lo := S07.sidePath v (continuumSide a) t
  let hi := S07.sideLeft v (continuumSide a) t
  match a with | .left => (hi - u, u - lo) | .right => (u - lo, hi - u)

def redirectedValues (v child : S07.CornerPath) (a : Side) (u : ℝ) (t : ℝ≥0) : ℝ × ℝ :=
  let τ := swallowingTime v (continuumSide a) u
  if (t : ℝ≥0∞) < τ then redirectSplit (v.2.val t) a u
  else child.2.val (t - τ.toNNReal)

def redirectCorner (v child : S07.CornerPath) (a : Side) (u : ℝ) : S07.CornerPath :=
  (swallowingTime v (continuumSide a) u + child.1,
    if H : IsCadlag (redirectedValues v child a u)
    then ⟨redirectedValues v child a u, H⟩ else emptyCorner.2)

def continuumTwoTargetLaw (z : ℝ × ℝ) (a : Side) (u : ℝ) :
    Measure (S07.CornerPath × S07.CornerPath) :=
  (S07.cornerLaw z).bind fun v =>
    (S07.cornerLaw (forkSplit v a u)).map (fun child => (v, redirectCorner v child a u))

/-- Two target branches in ONE actual auxiliary field on the prescribed disk. -/
def sameFieldTwoTargetLaw (z : ℝ × ℝ) (a : Side) (u : ℝ) :
    Measure (S07.CornerPath × S07.CornerPath) :=
  (S07.signedInputLaw z 0).map fun p =>
    let d := p.1
    let target := S04.boundaryLabel d.1.1.2.2 d.2
      ((if a = .left then -u else u) / (z.1 + z.2))
    (S07.branchPath (S07.branchInField d 0 p.2),
      S07.branchPath (S07.branchInField (d.1, target) 0 p.2))

def TwoTargetCoupling : Prop :=
  ∀ P b z, ConvergingStarts P b z → ∀ (a : Side) (h : ℕ → ℕ) (u : ℝ),
    (∀ n, h n < (b n).get a) →
    Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u) →
    0 < u → u < S07.coordinate (continuumSide a) z →
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → PeelingSequence × PeelingSequence) ×
        (S07.CornerPath × S07.CornerPath)), IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = discreteTwoTargetLaw (b (ι n)) a (h (ι n))) ∧
      μ.map Prod.snd = sameFieldTwoTargetLaw z a u ∧
      ∀ᵐ x ∂μ,
        MarkedPreterminal (P ∘ ι) (b ∘ ι) (fun n => (x.1 n).1) x.2.1 ∧
        MarkedPreterminal (P ∘ ι)
          (fun n => redirectStart (b (ι n)) a (h (ι n)))
          (fun n => (x.1 n).2) x.2.2

/-- Countable observations are finite projections of one common-field law.
The protocol factors through lengths, not the fresh quantum disk payload. -/
def LengthOnlyProtocol (R : S07.LaunchProtocol) : Prop :=
  S07.AdmissibleProtocol R ∧
  ∃ r : (n : ℕ) → (Fin n → S07.CornerPath) → ℝ → S07.LaunchSite × ℝ,
    ∀ n h u, R n h u = r n (fun i => (h i).2.1) u

/-- One consistent law for every protocol, and pathwise compatibility for countably
many targets in one field, chosen BEFORE the field is explored (p. 74: "chosen without
inspecting the fresh filling"). A protocol may launch again from the root towards a
target which is a function of the lengths of an earlier branch in the same field; the
exploration is specified for each fixed target up to null sets of the field, so nothing
holds pathwise there. Compatibility is said on the sample
space (disk, field): it reads uncountably many values, so it holds for almost no point
of an image law with a product sigma-algebra. -/
def CountableRouteConsistency : Prop :=
  ∀ z ∈ F04.positiveQuadrant,
    (∀ R, LengthOnlyProtocol R → IsProbabilityMeasure (S07.continuationLaw z 0 R) ∧
      ∀ k, ((S07.continuationLaw z 0 R).map (fun F (i : Fin (k + 1)) => F i)).map
        (fun F (i : Fin k) => F i.castSucc) =
          (S07.continuationLaw z 0 R).map (fun F (i : Fin k) => F i)) ∧
    ∀ u : ℕ → ℝ, (∀ n, 0 < u n ∧ u n < 1) → ∀ᵐ w ∂S07.signedInputLaw z 0, ∀ i j,
      S07.CompatibleBranches (S07.branchInField (S07.freshMarked w.1.1 (u i)) 0 w.2)
        (S07.branchInField (S07.freshMarked w.1.1 (u j)) 0 w.2)

example : forkLengths ⟨8, 3⟩ .left 4 6 = some ⟨1, 1⟩ := by decide
example : forkLengths ⟨2, 1⟩ .left 0 1 = none := by decide
example : redirectStart ⟨8, 3⟩ .left 6 = ⟨1, 10⟩ := by decide
example (z : ℝ × ℝ) (u : ℝ) :
    (redirectSplit z .left u).1 + (redirectSplit z .left u).2 = z.1 + z.2 := by
  simp [redirectSplit]
example (b : SideLengths) (w child : PeelingSequence) (a : Side) (h i j : ℕ)
    (H : crossingIndex b w a h = some i) (hj : j < i) :
    redirectSequence b w child a h j = w j := by simp [redirectSequence, H, hj]

end CriticalFK.S08
