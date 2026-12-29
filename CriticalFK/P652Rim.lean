import CriticalFK.S48DefsFan

/-! P652: nonempty inherited windows and their first eligible entries. -/
noncomputable section
open Set
open scoped Classical NNReal
namespace CriticalFK.P652
open S48

/-- The inherited interval is a nonempty subinterval of the original unit rim. -/
def Window (R : Rim) : Prop := 0 ≤ R.lo ∧ R.lo < R.hi ∧ R.hi ≤ 1

lemma window_whole (a : List ℕ) : Window (Rim.whole a) := by
  norm_num [Window, Rim.whole]

lemma window_start {w : Option (ℝ × ℝ)}
    (hw : ∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) :
    Window (startRim w) := by
  cases w with
  | none => exact window_whole []
  | some p => exact hw p rfl

lemma window_pass {R : Rim} (hR : Window R) (v : S07.CornerPath)
    (t : ℝ≥0) (s : S07.Side) (a : List ℕ) : Window (R.pass v t s a) := by
  unfold Rim.pass
  dsimp only
  split_ifs with h
  · exact ⟨hR.1.trans (le_max_left _ _), h, (min_le_left _ _).trans hR.2.2⟩
  · exact window_whole a

lemma window_child {R : Rim} (hR : Window R) (v : S07.CornerPath)
    (i : ℕ) (a : List ℕ) : Window (R.child v i a) := by
  unfold Rim.child
  split
  · exact window_whole a
  · split_ifs
    · exact window_whole a
    · exact window_pass hR _ _ _ _

lemma window_from (v : List ℕ → S07.CornerPath) (b a : List ℕ) {R : Rim}
    (hR : Window R) : Window (rimFrom v b R a) := by
  induction a generalizing b R with
  | nil => exact hR
  | cons i a ih => exact ih _ (window_child hR _ _ _)

lemma window_rim {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} (Φ : FanSpace T Z)
    (hw : ∀ p, Φ.start = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1)
    (z : Z) (a : List ℕ) : Window (Φ.rim z a) :=
  window_from _ _ _ (window_start hw)

/-- Choosing the first eligible entry has an explicit least-index rule. -/
def firstIndex (R : Rim) (m : ℕ → ℝ) : ℕ :=
  if h : ∃ j, m j ∈ Ioo R.lo R.hi then Nat.find h else 0

def firstTarget (R : Rim) (m : ℕ → ℝ) : ℝ := m (firstIndex R m)

lemma first_spec {R : Rim} {m : ℕ → ℝ} (h : ∃ j, m j ∈ Ioo R.lo R.hi) :
    R.First m (firstTarget R m) := by
  have he : firstIndex R m = Nat.find h := by unfold firstIndex; rw [dite_eq_left h]
  refine ⟨firstIndex R m, rfl, ?_, ?_⟩
  · unfold firstTarget; rw [he]; exact Nat.find_spec h
  · intro i hi
    rw [he] at hi
    exact Nat.find_min h hi

lemma first_unique {R : Rim} {m : ℕ → ℝ} {u v : ℝ}
    (hu : R.First m u) (hv : R.First m v) : u = v := by
  obtain ⟨i, hi, hui, hni⟩ := hu
  obtain ⟨j, hj, hvj, hnj⟩ := hv
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hnj i h (hi ▸ hui))
    · exact h
    · exact False.elim (hni j h (hj ▸ hvj))
  exact hi.symm.trans (hij ▸ hj)

lemma first_of_dense {R : Rim} (hR : Window R) {m : ℕ → ℝ}
    (hm : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j, m j ∈ Ioo a b) :
    R.First m (firstTarget R m) :=
  first_spec (hm R.lo R.hi hR.1 hR.2.1 hR.2.2)

end CriticalFK.P652

#print axioms CriticalFK.P652.window_rim
#print axioms CriticalFK.P652.first_of_dense
