import CriticalFK.F10WordSplit

/-! Pathwise splitting of the full oscillation into two maximal events. -/
noncomputable section
open scoped BigOperators ENNReal
namespace CriticalFK.F10

def largePartialSum {n : ℕ} (v : Fin n → ℤ) (H : ℝ) : Prop :=
  ∃ t : ℕ, t ≤ n ∧ H < |(partialSum v t : ℝ)|

theorem oscillation_le_of_partialSum_bound {n : ℕ} (v : Fin n → ℤ) {H : ℝ}
    (hH : 0 ≤ H) (h : ∀ t : ℕ, t ≤ n → |(partialSum v t : ℝ)| ≤ H) :
    oscillation v ≤ 2 * H := by
  unfold oscillation
  apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * H)).mp
  apply Finset.sup_le
  intro t ht
  apply Finset.sup_le
  intro u hu
  apply Nat.le_floor
  have ht' := h t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have hu' := h u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))
  have hh := abs_sub_le (partialSum v t : ℝ) 0 (partialSum v u : ℝ)
  simp only [sub_zero, zero_sub, abs_neg] at hh
  simpa only [ ← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using
    hh.trans (by linarith)

theorem oscillation_append_bound {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    {H : ℝ} (hH : 0 ≤ H)
    (hu : ∀ t : ℕ, t ≤ m → |(partialSum u t : ℝ)| ≤ H)
    (hv : ∀ t : ℕ, t ≤ n → |(partialSum v t : ℝ)| ≤ H) :
    oscillation (Fin.append u v) ≤ 4 * H := by
  have hb : ∀ t : ℕ, t ≤ m + n → |(partialSum (Fin.append u v) t : ℝ)| ≤ 2 * H := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [partialSum_append_left u v htm]
      exact (hu t htm).trans (by linarith)
    · have hmt : m ≤ t := by omega
      rw [← Nat.add_sub_of_le hmt, partialSum_append_right, Int.cast_add]
      simpa only [two_mul] using (abs_add_le _ _).trans (add_le_add (hu m le_rfl) (hv (t - m) (by omega)))
  have h := oscillation_le_of_partialSum_bound (Fin.append u v) (by positivity) hb
  linarith

theorem large_oscillation_append {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    {H : ℝ} (hH : 0 ≤ H) (h : 4 * H < oscillation (Fin.append u v)) :
    largePartialSum u H ∨ largePartialSum v H := by
  by_contra hh
  push_neg at hh
  have hu : ∀ t : ℕ, t ≤ m → |(partialSum u t : ℝ)| ≤ H := by
    intro t ht
    exact le_of_not_gt (fun hg => hh.1 ⟨t, ht, hg⟩)
  have hv : ∀ t : ℕ, t ≤ n → |(partialSum v t : ℝ)| ≤ H := by
    intro t ht
    exact le_of_not_gt (fun hg => hh.2 ⟨t, ht, hg⟩)
  exact not_lt_of_ge (oscillation_append_bound u v hH hu hv) h

theorem pointMass_large_range_split (q : ℤ → ℝ≥0∞) (m n : ℕ) (y : ℤ)
    {H : ℝ} (hH : 0 ≤ H) (B : ℝ≥0∞)
    (hm : ∀ z : ℤ, wordMass q m (fun v => partialSum v m = z) ≤ B)
    (hn : ∀ z : ℤ, wordMass q n (fun v => partialSum v n = z) ≤ B) :
    wordMass q (m + n) (fun v => partialSum v (m + n) = y ∧ 4 * H < oscillation v) ≤
      B * (wordMass q m (fun v => largePartialSum v H) +
        wordMass q n (fun v => largePartialSum v H)) := by
  let E : (Fin (m + n) → ℤ) → Prop := fun w => partialSum w (m + n) = y ∧
    largePartialSum (fun i => w (Fin.castAdd n i)) H
  let F : (Fin (m + n) → ℤ) → Prop := fun w => partialSum w (m + n) = y ∧
    largePartialSum (fun i => w (Fin.natAdd m i)) H
  calc
    _ ≤ wordMass q (m + n) (fun w => E w ∨ F w) := by
      apply wordMass_mono
      intro w hw
      have hg := large_oscillation_append (fun i => w (Fin.castAdd n i))
        (fun i => w (Fin.natAdd m i)) hH
      rw [Fin.append_castAdd_natAdd] at hg
      rcases hg hw.2 with hu | hv
      · exact Or.inl ⟨hw.1, hu⟩
      · exact Or.inr ⟨hw.1, hv⟩
    _ ≤ wordMass q (m + n) E + wordMass q (m + n) F := wordMass_or_le _ _ _ _
    _ ≤ B * wordMass q m (fun v => largePartialSum v H) +
        B * wordMass q n (fun v => largePartialSum v H) :=
      add_le_add (endpoint_split_left q m n y (fun v => largePartialSum v H) B hn)
        (endpoint_split_right q m n y (fun v => largePartialSum v H) B hm)
    _ = _ := (mul_add _ _ _).symm

end CriticalFK.F10
