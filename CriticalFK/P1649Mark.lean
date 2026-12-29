import CriticalFK.P965Defs

/-! P1649: the marked places of `P965.Mark` and some more. All of them are readings in the sense of `P1645.Seen`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965

/-- `P965.Mark` with three more kinds of places: the two ends of a rim, and the inner cuts of a ring counted from the other end (a right ring is
read backwards). A bridge is taken only at a cut, and a place passes to the sides only if it is near the rim. -/
inductive Mark (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) :
    S12.Address → Option F14.Side → (ℕ → ℤ) → Prop
  | zero (n) : Mark X P h m n none fun _ => 0
  | full (n) : Mark X P h m n none fun j => rimLen (X j) n
  | low {n s t u} : IsCut h n t → IsCut h n u → Mark X P h m n (some s) (lowAt X P h m n t u s)
  | slice {n s i t} {N : ℕ → ℕ} : RingCut h i n t →
      (∀ᶠ j in atTop, ∃ z e runs, jumpAt (X j) (P j) h m n i z e ∧ e.step = .face s runs ∧ N j = runs.length) →
      Mark X P h m n (some s) fun j =>
        lowAt X P h m n (.beforeJump i) (.beforeJump i) s j + N j - ⌊(N j : ℝ) * mosaicTime m t⌋₊
  | source (n) : Mark X P h m n none fun j => sourceAt (X j) n
  | target (n) : Mark X P h m n none fun j => targetAt (X j) n
  | blue {a b t} : .central a b ∈ mosaicRequests h → (t = a ∨ t = b) →
      Mark X P h m [] none fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime m t⌋₊
  | red {a b t} : .central a b ∈ mosaicRequests h → (t = a ∨ t = b) →
      Mark X P h m [0] none fun j =>
        (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime m t⌋₊
  | ring {n n' i t} {y : ℕ → ℤ} : RingCut h i n t →
      (∀ᶠ j in atTop, ∃ z e s runs, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .face s runs ∧
        y j = (runs.sum : ℤ) - innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) →
      Mark X P h m n' none y
  | inner {n n' i t} {y : ℕ → ℤ} : RingCut h i n t →
      (∀ᶠ j in atTop, ∃ z e s runs, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .face s runs ∧
        y j = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) →
      Mark X P h m n' none y
  | fall_left {n y} (K : ℤ) : Mark X P h m n none y → (∀ᶠ j in atTop, -K ≤ y j ∧ y j ≤ rimLen (X j) n + K) →
      Mark X P h m n (some .left) fun j => (targetAt (X j) n - 1 - y j) % rimLen (X j) n
  | fall_right {n y} (K : ℤ) : Mark X P h m n none y → (∀ᶠ j in atTop, -K ≤ y j ∧ y j ≤ rimLen (X j) n + K) →
      Mark X P h m n (some .right) fun j => (y j - targetAt (X j) n - 1) % rimLen (X j) n
  | born_left {n n' i y} {b : ℕ → ℕ} : IsCut h n (.beforeJump i) → Mark X P h m n (some .left) y →
      (∀ᶠ j in atTop, ∃ z e k, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .bridge .left k ∧
        b j = z.frame.left.length) → Mark X P h m n' none fun j => b j - 1 - y j
  | born_right {n n' i y} {b k : ℕ → ℕ} : IsCut h n (.beforeJump i) → Mark X P h m n (some .right) y →
      (∀ᶠ j in atTop, ∃ z e, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .bridge .right (k j) ∧
        b j = z.frame.right.length) → Mark X P h m n' none fun j => y j - (b j - k j)

end CriticalFK.P1649
