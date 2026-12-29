import CriticalFK.P1230Step

/-! P1727: the ends of an interval of slots in the limit: a jump keeps nothing of it or a part of positive length. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1727
open S48 S08 S07 P660 P909 P1230

/-- The two ends of what a jump keeps are different, if the path avoids the ends of the interval. -/
theorem gap_ne {v : CornerPath} (hR : CornerRegular v) (hP : Polarity v) {t : ℝ≥0} {a : Side} (hj : IsJump v (t, a)) {x y : ℝ}
    (hyu : y ≤ sidePath v a 0) (hne : x ≠ y) (hx : x ≠ sidePath v a 0 → Sep v a x) (hy : y ≠ sidePath v a 0 → Sep v a y) :
    min (lowest v a t) y - max (sidePath v a t) x ≠ 0 := by
  have hbd : BddBelow (sidePath v a '' {r | r < t}) := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P183.sidePath_nonneg hR a r⟩
  have h0 : lowest v a t ≤ sidePath v a 0 := csInf_le hbd ⟨0, hj.1, rfl⟩
  have hl := land_ne hR hP hj
  have hX : ∀ h, Sep v a h → sidePath v a t ≠ h := fun h hs he => by
    obtain ⟨ε, hε, h1⟩ := hs t hj.2.1
    have := h1 t le_rfl
    rw [he, sub_self, abs_zero] at this; linarith
  have hL : ∀ h, Sep v a h → lowest v a t ≠ h := fun h hs he => by
    obtain ⟨ε, hε, h1⟩ := hs t hj.2.1
    obtain ⟨_, ⟨r, h2, rfl⟩, h3⟩ := exists_lt_of_csInf_lt (s := sidePath v a '' {r | r < t}) ⟨_, 0, hj.1, rfl⟩
      (show sInf (sidePath v a '' {r | r < t}) < h + ε by change lowest v a t < _; linarith)
    have h4 : lowest v a t ≤ sidePath v a r := csInf_le hbd ⟨r, h2, rfl⟩
    have h5 := h1 r (le_of_lt h2)
    rw [abs_of_nonneg (by linarith)] at h5; linarith
  intro h
  have he : min (lowest v a t) y = max (sidePath v a t) x := by linarith
  have h1 : x < y := by
    refine lt_of_le_of_ne ?_ hne
    calc x ≤ _ := le_max_right _ _
      _ = _ := he.symm
      _ ≤ y := min_le_right _ _
  have hSx := hx (by linarith : x < sidePath v a 0).ne
  by_cases hyu' : y = sidePath v a 0
  · rw [min_eq_left (by linarith)] at he
    rcases max_choice (sidePath v a t) x with h2 | h2 <;> rw [h2] at he
    · exact hl he.symm
    · exact hL x hSx he
  · rcases min_choice (lowest v a t) y with h3 | h3 <;> rcases max_choice (sidePath v a t) x with h2 | h2 <;> rw [h2, h3] at he
    · exact hl he.symm
    · exact hL x hSx he
    · exact hX y (hy hyu') he.symm
    · exact hne he.symm

variable {k : ℕ → ℕ}

theorem tendsto_add {f : ℕ → ℕ} {x : ℝ} (hk : Tendsto k atTop atTop) (c : ℕ) (hf : Tendsto (fun n => (f n : ℝ) / k n) atTop (𝓝 x)) :
    Tendsto (fun n => ((f n + c : ℕ) : ℝ) / k n) atTop (𝓝 x) := by
  have := hf.add (tendsto_small hk c)
  rw [add_zero] at this
  refine this.congr fun n => ?_
  push_cast; ring

/-- A difference of two numbers whose limits are different is finally 0 or of the order of `k`. -/
theorem zero_or_long (hk : Tendsto k atTop atTop) {f g : ℕ → ℕ} {x y : ℝ} (hf : Tendsto (fun n => (f n : ℝ) / k n) atTop (𝓝 x))
    (hg : Tendsto (fun n => (g n : ℝ) / k n) atTop (𝓝 y)) (h : x - y ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n - g n = 0 ∨ C * k n ≤ ((f n - g n : ℕ) : ℝ) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨1, one_pos, (less_of hk hf hg (by linarith)).mono fun n hn => .inl (by omega)⟩
  · refine ⟨(x - y) / 2, by linarith, ?_⟩
    have h2 := tendsto_sub hf hg
    rw [max_eq_left h1.le] at h2
    filter_upwards [h2.eventually_const_le (show (x - y) / 2 < x - y by linarith), hk.eventually_gt_atTop 0] with n h3 h4
    have h5 : (0 : ℝ) < k n := by exact_mod_cast h4
    exact .inr ((le_div_iff₀ h5).1 h3)

theorem tendsto_min {f g : ℕ → ℕ} {x y : ℝ} (hf : Tendsto (fun n => (f n : ℝ) / k n) atTop (𝓝 x))
    (hg : Tendsto (fun n => (g n : ℝ) / k n) atTop (𝓝 y)) : Tendsto (fun n => ((min (f n) (g n) : ℕ) : ℝ) / k n) atTop (𝓝 (min x y)) :=
  (hf.min hg).congr fun n => by rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]

theorem tendsto_max {f g : ℕ → ℕ} {x y : ℝ} (hf : Tendsto (fun n => (f n : ℝ) / k n) atTop (𝓝 x))
    (hg : Tendsto (fun n => (g n : ℝ) / k n) atTop (𝓝 y)) : Tendsto (fun n => ((max (f n) (g n) : ℕ) : ℝ) / k n) atTop (𝓝 (max x y)) :=
  (hf.max hg).congr fun n => by rw [Nat.cast_max, max_div_div_right (Nat.cast_nonneg _)]

/-- Limits of the ends of `[A, B)` in heights on the side `a`; `u` is the place of the target. -/
def lowLim (u : ℝ) (a : F14.Side) (α β : ℝ) : ℝ := match a with | .left => max (u - β) 0 | .right => max (α - u) 0
def highLim (u : ℝ) (a : F14.Side) (α β : ℝ) : ℝ := match a with | .left => max (u - α) 0 | .right => max (β - u) 0

end CriticalFK.P1727
