import CriticalFK.S08DefsLaws
import CriticalFK.S03DefsDisks
import CriticalFK.S09DefsCouplings

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

def rawCoordinate {n : ℕ} (w : Fin n → S08.RawMove) (a : F14.Side) (j : ℕ) : ℝ :=
  match a with | .left => (S08.wordVector w j).1 | .right => (S08.wordVector w j).2

def survivesAtTop {n : ℕ} (w : Fin n → S08.RawMove) (a : F14.Side) : Prop :=
  ∀ k ≤ n, 0 ≤ rawCoordinate w a k

/-- Completed successes only: first loss is exactly one below the old top.
An incomplete run or a final unsuccessful loss does not enter this statistic. -/
def completedSwitch {n : ℕ} (w : Fin n → S08.RawMove)
    (a : F14.Side) (s t : ℕ) : Prop :=
  s < t ∧ t ≤ n ∧ rawCoordinate w a t = rawCoordinate w a s - 1 ∧
    ∀ k, s ≤ k → k < t → rawCoordinate w a s ≤ rawCoordinate w a k

def switchString {n k : ℕ} (w : Fin n → S08.RawMove)
    (a : Fin (k + 1) → F14.Side) (t : Fin (k + 1) → ℕ) : Prop :=
  StrictMono t ∧ ∀ i : Fin k,
    a i.succ = (a i.castSucc).other ∧
    completedSwitch w (a i.castSucc) (t i.castSucc) (t i.succ)

def longSwitchString {n : ℕ} (w : Fin n → S08.RawMove) (duration : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ a t, switchString (k := k) w a t ∧
    duration ≤ ((t (Fin.last k) - t 0 : ℕ) : ℝ)

def rawCriticalWordLaw (n : ℕ) : Measure (Fin n → S08.RawMove) :=
  S08.rawWordLaw S03.cStar S03.f S03.gTilde n

def compactWordLaw (P : ℝ) (b : S08.SideLengths) (n : ℕ) :
    Measure (Fin n → S08.RawMove) :=
  S08.weightedWordLaw S03.cStar S03.f S03.gTilde b n

example (a : F14.Side) : survivesAtTop (fun i : Fin 0 => i.elim0) a := by
  intro k hk
  have : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  cases a <;> simp [rawCoordinate, S08.wordVector]

example {n : ℕ} (w : Fin n → S08.RawMove) (a : F14.Side) (s : ℕ) :
    ¬ completedSwitch w a s s := by simp [completedSwitch]

end CriticalFK.S09
