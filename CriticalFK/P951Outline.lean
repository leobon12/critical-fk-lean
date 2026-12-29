import CriticalFK.P799Plan
import CriticalFK.P160Slots

/-! P951: two independent ingredients for preservation of eligible prefixes. -/
noncomputable section
namespace CriticalFK.P951
open I01 S03 S08 S48 P490 P656 P799

/-- New survivor boundary occurrences cannot belong to the inherited list. -/
def ReplacementFresh : Prop :=
  ∀ k (x : FiniteSample k) z a, IsPeelEvent x z a → ∀ eligible,
    OldBoundary eligible z.disk → ∀ v,
    v ∈ a.after.disk.boundary → v ∉ z.disk.boundary → v ∉ eligible

/-- The list interpreter preserves prefixes when its replacement entries are fresh. -/
def SlotPrefixes : Prop :=
  ∀ (eligible : List ℕ) (n : SideLengths) (b c : SlotFrame) inst,
    SidePrefix eligible b n →
    (match inst with
      | .bridge _ _ _ => True
      | .face _ _ replacement _ => ∀ v ∈ replacement, v ∉ eligible) →
    applySlot b inst = some c → SidePrefix eligible c (clamp n c.lengths)

theorem Gap2_plan (hu : SlotPrefixes) (hf : ReplacementFresh) : P799.Gap2 := by
  intro k x z a ha eligible n ho hn
  apply hu eligible n z.frame a.after.frame a.instruction hn ?_ ha.2.2.1
  have hm := ha.2.2.2.2
  cases hi : a.instruction with
  | bridge s j paired => trivial
  | face s degree replacement coincide =>
    cases hs : a.step with
    | bridge s' j => simp [hi, hs] at hm
    | face s' runs =>
      simp only [hi, hs] at hm
      intro v hv
      exact hf k x z a ha eligible ho v (hm.2.2.2.1 v hv).1 (hm.2.2.2.1 v hv).2

end CriticalFK.P951
