import CriticalFK.F14Definitions
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

namespace CriticalFK.F14

private theorem segment_length_from (p t s : ℕ) (w : Word)
    (h : IsSegmentFrom p t s w) : w.length ≤ t := by
  induction t generalizing s w with
  | zero => simp_all [IsSegmentFrom]
  | succ t ih =>
    cases w with
    | nil => simp
    | cons a w =>
      have hw := ih (a.next s) w h.2.2
      simpa using Nat.succ_le_succ hw

private theorem segment_valid_from (p t s : ℕ) (w : Word)
    (h : IsSegmentFrom p t s w) : ValidWord s w := by
  induction t generalizing s w with
  | zero => simp_all [IsSegmentFrom, ValidWord]
  | succ t ih =>
    cases w with
    | nil => trivial
    | cons a w => exact ⟨h.2.1, ih _ _ h.2.2⟩

private theorem segment_stops_from (p t s : ℕ) (w : Word)
    (h : IsSegmentFrom p t s w) :
    w.length = t ∨ ¬ InBand p (endPerimeter s w) := by
  induction t generalizing s w with
  | zero => left; simp_all [IsSegmentFrom]
  | succ t ih =>
    cases w with
    | nil => exact Or.inr h
    | cons a w =>
      rcases ih _ _ h.2.2 with he | he
      · exact Or.inl (by simpa using congrArg Nat.succ he)
      · exact Or.inr he

theorem segment_nonempty {p budget : ℕ} {w : Word}
    (h : IsSegment p budget w) : w ≠ [] := by
  rcases h with ⟨hp, ht, h⟩
  cases budget with
  | zero => omega
  | succ t =>
    intro hw
    subst w
    exact h ⟨by omega, by omega⟩

theorem segment_length_le {p budget : ℕ} {w : Word}
    (h : IsSegment p budget w) : w.length ≤ budget :=
  segment_length_from _ _ _ _ h.2.2

theorem segment_valid {p budget : ℕ} {w : Word}
    (h : IsSegment p budget w) : ValidWord p w :=
  segment_valid_from _ _ _ _ h.2.2

theorem segment_stops {p budget : ℕ} {w : Word}
    (h : IsSegment p budget w) :
    w.length = budget ∨ ¬ InBand p (endPerimeter p w) :=
  segment_stops_from _ _ _ _ h.2.2

/-- A bridge keeps at least (s-2)/2; a face removes at most one slot. -/
private theorem one_step_lower {p s : ℕ} {a : Step}
    (hp : 8 ≤ p) (hband : InBand p s) (ha : a.Valid s) :
    p ≤ 8 * a.next s := by
  rcases hband with ⟨hl, hu⟩
  cases a with
  | bridge side j => simp only [Step.Valid, Step.next] at *; omega
  | face side runs => simp only [Step.Valid, Step.next] at *; omega

private theorem endpoint_lower_from {p : ℕ} (hp : 8 ≤ p)
    (t s : ℕ) (w : Word) (hs : p ≤ 8 * s)
    (h : IsSegmentFrom p t s w) : p ≤ 8 * endPerimeter s w := by
  induction t generalizing s w with
  | zero =>
    have hw : w = [] := h
    subst w
    exact hs
  | succ t ih =>
    cases w with
    | nil => exact hs
    | cons a w =>
      exact ih (a.next s) w (one_step_lower hp h.1 h.2.1) h.2.2

theorem segment_endpoint_lower {p budget : ℕ} {w : Word}
    (hp : 8 ≤ p) (h : IsSegment p budget w) :
    p ≤ 8 * endPerimeter p w :=
  endpoint_lower_from hp _ _ _ (by omega) h.2.2

theorem children_length (p : ℕ) (w : Word) :
    (children p w).length = w.length + 1 := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp [children, ih, Nat.add_assoc]

theorem bridge_tree_witness :
    BalancedTree (fun _ => 1)
      (.node 2 [.bridge .left 0] []) := by
  apply BalancedTree.node
  · simp [IsSegment, IsSegmentFrom, InBand, Step.Valid]
  · simp [children, Step.child, Step.next]
  · simp

theorem increment_exact {s : ℕ} {a : Step} (h : a.Valid s) :
    (a.next s : ℤ) = s + a.increment := by
  cases a with
  | bridge side j => simp only [Step.Valid, Step.next, Step.increment] at *; omega
  | face side runs => simp only [Step.Valid, Step.next, Step.increment] at *; omega

end CriticalFK.F14
