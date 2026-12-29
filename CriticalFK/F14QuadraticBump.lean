import CriticalFK.F14RawTailBounds

namespace CriticalFK.F14
open Real

/-- A bounded quadratic bump supported in the middle half of the stopping band. -/
noncomputable def perimeterBump (p : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - 16 * (x / p - 1) ^ 2)

lemma perimeterBump_nonneg (p : ℕ) (x : ℝ) : 0 ≤ perimeterBump p x := le_max_left _ _

lemma perimeterBump_le_one (p : ℕ) (x : ℝ) : perimeterBump p x ≤ 1 := by
  apply max_le (by norm_num)
  nlinarith [sq_nonneg (x / p - 1)]

lemma perimeterBump_center {p : ℕ} (hp : 0 < p) : perimeterBump p p = 1 := by
  simp [perimeterBump, div_self (by exact_mod_cast hp.ne' : (p : ℝ) ≠ 0)]

lemma perimeterBump_pos_bounds {p : ℕ} (hp : 0 < p) {x : ℝ}
    (hx : 0 < perimeterBump p x) : (3 / 4 : ℝ) * p < x ∧ x < (5 / 4 : ℝ) * p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hh : 0 < 1 - 16 * (x / p - 1) ^ 2 := by
    exact (lt_max_iff.mp hx).resolve_left (lt_irrefl 0)
  have hl : (3 / 4 : ℝ) < x / p := by nlinarith [sq_nonneg (x / p - 1)]
  have hu : x / p < (5 / 4 : ℝ) := by nlinarith [sq_nonneg (x / p - 1)]
  exact ⟨(lt_div_iff₀ hp0).mp hl, (div_lt_iff₀ hp0).mp hu⟩

lemma perimeterBump_zero_outside {p s : ℕ} (hp : 0 < p) (hs : ¬ InBand p s) :
    perimeterBump p s = 0 := by
  apply le_antisymm _ (perimeterBump_nonneg p s)
  by_contra hn
  obtain ⟨hl, hu⟩ := perimeterBump_pos_bounds hp (lt_of_not_ge hn)
  apply hs
  constructor
  · have h : (p : ℝ) ≤ 2 * s := by nlinarith
    exact_mod_cast h
  · have h : (s : ℝ) ≤ 2 * p := by nlinarith
    exact_mod_cast h

lemma perimeterBump_quadratic_lower {p : ℕ} {x : ℝ}
    (hx : 0 < perimeterBump p x) (z : ℝ) :
    perimeterBump p x - 32 * (x / p - 1) * (z / p) - 16 * (z / p) ^ 2 ≤
      perimeterBump p (x + z) := by
  have hh : 0 ≤ 1 - 16 * (x / p - 1) ^ 2 :=
    ((lt_max_iff.mp hx).resolve_left (lt_irrefl 0)).le
  rw [perimeterBump, max_eq_right hh]
  calc
    _ = 1 - 16 * ((x + z) / p - 1) ^ 2 := by ring
    _ ≤ _ := le_max_right _ _

lemma perimeterBump_slope_bound {p : ℕ} {x : ℝ}
    (hx : 0 < perimeterBump p x) : |32 * (x / p - 1)| ≤ 8 := by
  have hh : 0 < 1 - 16 * (x / p - 1) ^ 2 :=
    (lt_max_iff.mp hx).resolve_left (lt_irrefl 0)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x / p - 1)]

end CriticalFK.F14
