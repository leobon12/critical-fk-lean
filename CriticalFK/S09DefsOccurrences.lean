import CriticalFK.S09DefsBoundary
import CriticalFK.S09DefsBranchLabels
import CriticalFK.S08DefsConvergence

/-! Comparison readouts of S08 explorations, NOT a second peeling model.
Global vertex names are arbitrary natural labels; only their equality is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

structure OccurrenceReadout where
  word : S08.PeelingSequence
  finiteRecord : ℕ → S08.FiniteExploration
  frontier : ℕ → S08.Filling
  vertex : ℕ → F14.Occurrence → ℕ

def occurrenceOffset (b : S08.SideLengths) (o : F14.Occurrence) : ℕ :=
  match o.side with | .left => o.height | .right => b.perimeter - 1 - o.height

def nextOccurrence (b : S08.SideLengths) (a : F14.Step)
    (o : F14.Occurrence) : Option F14.Occurrence :=
  match a with
  | .bridge s j => S08.bridgeOccurrence b s j o
  | .face s runs =>
    if runs.length = 1 ∧ o.side = s ∧ o.height = b.get s then
      some ⟨s.other, b.get s.other⟩ else some o

def ValidOccurrence (b : S08.SideLengths) (r : OccurrenceReadout)
    (i : ℕ) (o : F14.Occurrence) : Prop :=
  ∃ c, S08.beforeLengths b r.word i = some c ∧ o.Valid c.left c.right

/-- Fixed completed pre/post state, including its matched coordinate value.
This is not mere convergence of the ordinary time parameter. -/
def Proposes {D : Type} (b : ℕ → S08.SideLengths) (P : ℕ → ℝ)
    (r : ℕ → OccurrenceReadout) (β : S07.Branch D)
    (i : ℕ → ℕ) (o : ℕ → F14.Occurrence) (z : ℂ) : Prop :=
  ∃ (t : ℝ≥0) (post : Bool) (a : F14.Side) (h : ℝ),
    (t : ℝ≥0∞) < (S07.branchPath β).1 ∧ (post = false → 0 < t) ∧
    0 ≤ h ∧ h ≤ stateHeight (S07.branchPath β) (S08.continuumSide a) t post ∧
    (∀ᶠ n in atTop, ValidOccurrence (b n) (r n) (i n) (o n) ∧ (o n).side = a) ∧
    Tendsto (fun n => (i n : ℝ) / F05.peelingTime (P n)) atTop (𝓝 (t : ℝ)) ∧
    Tendsto (fun n => ((o n).height : ℝ) / P n) atTop (𝓝 h) ∧
    (∃ c : ℕ → S08.SideLengths,
      (∀ᶠ n in atTop, S08.beforeLengths (b n) (r n).word (i n) = some (c n)) ∧
      Tendsto (fun n => ((c n).get a : ℝ) / P n) atTop
        (𝓝 (stateHeight (S07.branchPath β) (S08.continuumSide a) t post))) ∧
    z = Bstate β (S08.continuumSide a) t post h

def Persists {D : Type} (b : ℕ → S08.SideLengths) (P : ℕ → ℝ)
    (r : ℕ → OccurrenceReadout) (β : S07.Branch D) (v : ℕ → ℕ) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < (S07.branchPath β).1 →
    ∀ᶠ n in atTop, ∃ o : F14.Occurrence,
      ValidOccurrence (b n) (r n) ⌊(H : ℝ) * F05.peelingTime (P n)⌋₊ o ∧
      (r n).vertex ⌊(H : ℝ) * F05.peelingTime (P n)⌋₊ o = v n

example (b : S08.SideLengths) (o : F14.Occurrence) :
    nextOccurrence b (.face .left [0,0]) o = some o := by simp [nextOccurrence]

example : occurrenceOffset ⟨2,3⟩ ⟨.left,0⟩ = 0 := rfl

end CriticalFK.S09
