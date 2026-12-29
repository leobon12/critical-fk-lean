import CriticalFK.P661Caller

/-! P661: places and order of the list entries in the limit. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

/-- Order of two entries, read from their places; `none`: not on the rim. -/
def orderOf : Option ℝ → Option ℝ → ℕ
  | some p, some q => if p ≤ q then 0 else 1
  | none, some _ => 1
  | _, none => 0

/-- Order of two finite entries, from their numbers in the boundary list. -/
theorem order_tendsto {n : ℕ → ℕ} {s t : ℕ → ℕ} {p q : Option ℝ} (hn : ∀ᶠ j in atTop, 0 < n j)
    (hs : match p with
      | some x => (∀ᶠ j in atTop, s j < n j) ∧ Tendsto (fun j => (s j : ℝ) / n j) atTop (𝓝 x)
      | none => ∀ᶠ j in atTop, s j = n j)
    (ht : match q with
      | some x => (∀ᶠ j in atTop, t j < n j) ∧ Tendsto (fun j => (t j : ℝ) / n j) atTop (𝓝 x)
      | none => ∀ᶠ j in atTop, t j = n j)
    (hne : ∀ x y, p = some x → q = some y → x = y → ∀ j, s j = t j) :
    ∀ᶠ j in atTop, (if s j ≤ t j then 0 else 1) = orderOf p q := by
  rcases p with _ | x <;> rcases q with _ | y <;> simp only at hs ht
  · filter_upwards [hs, ht] with j a b; simp [a, b, orderOf]
  · filter_upwards [hs, ht.1] with j a b; simp [a, orderOf, b]
  · filter_upwards [hs.1, ht] with j a b; simp [b, orderOf, a.le]
  · rcases lt_trichotomy x y with h | h | h
    · filter_upwards [hn, hs.2.eventually_lt ht.2 h] with j a b
      have a' : (0 : ℝ) < n j := by exact_mod_cast a
      have : s j < t j := by exact_mod_cast (div_lt_div_iff_of_pos_right a').1 b
      simp [this.le, orderOf, h.le]
    · refine Eventually.of_forall fun j => ?_
      simp [hne x y rfl rfl h j, orderOf, h]
    · filter_upwards [hn, ht.2.eventually_lt hs.2 h] with j a b
      have a' : (0 : ℝ) < n j := by exact_mod_cast a
      have : t j < s j := by exact_mod_cast (div_lt_div_iff_of_pos_right a').1 b
      have h1 : ¬ s j ≤ t j := not_le.2 this
      have h2 : ¬ x ≤ y := not_le.2 h
      simp only [orderOf, h1, h2, ite_false]

end CriticalFK.P661
