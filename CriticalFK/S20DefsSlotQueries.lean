import CriticalFK.S20DefsRecords
import CriticalFK.S20DefsEntropy

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace CriticalFK.S20

/-- Unswept portions of the chosen side, including the exact monogon and
zero-detachment conventions. Sublist is occurrence-level, not vertex-level. -/
def ClearOf (b : S08.SlotFrame) (a : S08.SlotInstruction)
    (side : F14.Side) (I : List ℕ) : Prop :=
  I.Sublist (b.sideList side) ∧
  match a with
  | .bridge s j _ => s = side → I.Sublist ((b.sideList s).take ((b.sideList s).length - j - 2))
  | .face s k _ _ => s = side → k = 1 → I.Sublist (b.sideList s).dropLast

def ClearHistory (side : F14.Side) (I : List ℕ) :
    S08.SlotFrame → List S08.SlotInstruction → Prop
  | b, [] => I.Sublist (b.sideList side)
  | b, a :: w => ClearOf b a side I ∧
      ∃ c, S08.applySlot b a = some c ∧ ClearHistory side I c w

/-- Finite query histories record the prescription and only its revealed
value. They deliberately do not contain other helpers' complete payloads. -/
def queryHistory {A : Type*} (next : List (ℕ × A) → ℕ) (pool : ℕ → A) :
    ℕ → List (ℕ × A)
  | 0 => []
  | n + 1 => let h := queryHistory next pool n
    h ++ [(next h, pool (next h))]

def FollowsQuery {A : Type*} (next : List (ℕ × A) → ℕ) (h : List (ℕ × A)) : Prop :=
  ∀ i : Fin h.length, (h[i]).1 = next (h.take i.val)

def FreshQuery {A : Type*} (next : List (ℕ × A) → ℕ) : Prop :=
  ∀ h, FollowsQuery next h → next h ∉ h.map Prod.fst

def queryAtom {A : Type*} [MeasurableSpace A] (μ : ℕ → Measure A)
    (h : List (ℕ × A)) : ℝ≥0∞ :=
  (h.map (fun a => μ a.1 {a.2})).prod

example : ClearOf ⟨0, 9, [1, 2, 3, 4], []⟩ (.bridge .left 0 4) .left [1, 2] := by
  simp only [ClearOf, S08.SlotFrame.sideList]
  decide
example : ¬ ClearOf ⟨0, 9, [1, 2], []⟩ (.bridge .left 0 2) .left [2] := by
  simp only [ClearOf, S08.SlotFrame.sideList]
  decide
example {A : Type*} (next : List (ℕ × A) → ℕ) (x : ℕ → A) :
    queryHistory next x 0 = [] := rfl
example {A : Type*} [MeasurableSpace A] (μ : ℕ → Measure A) : queryAtom μ [] = 1 := rfl

end CriticalFK.S20
