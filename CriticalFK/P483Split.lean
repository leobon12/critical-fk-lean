import CriticalFK.S48DefsFinite

/-! P483: the uniform split is measurable in the uniform number and converges to it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F14 S08

lemma measurable_splitOf (k : ℕ) : Measurable (S48.splitOf k) := by
  have h : Measurable fun u : unitInterval => ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ :=
    Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  exact (Measurable.of_discrete (f := fun m : ℕ => (⟨min m (k - 2), k - 2 - min m (k - 2)⟩ : SideLengths))).comp h

lemma split_near {k : ℕ} (hk : 2 ≤ k) (u : unitInterval) :
    |((S48.splitOf k u).left : ℝ) - u * k| ≤ 2 ∧ |((S48.splitOf k u).right : ℝ) - (1 - u) * k| ≤ 4 := by
  obtain ⟨u, h0, h1⟩ := u
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set m := min ⌊u * ((k - 1 : ℕ) : ℝ)⌋₊ (k - 2) with hm
  have e : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hf1 := Nat.floor_le (show 0 ≤ u * ((k - 1 : ℕ) : ℝ) by positivity)
  have hf2 := Nat.lt_floor_add_one (u * ((k - 1 : ℕ) : ℝ))
  rw [e] at hf1 hf2
  have hle : (m : ℝ) ≤ u * (k - 1) := by
    refine le_trans ?_ hf1
    rw [← e]; exact_mod_cast min_le_left _ _
  have hge : u * k - 2 ≤ m := by
    rcases min_choice ⌊u * ((k - 1 : ℕ) : ℝ)⌋₊ (k - 2) with h | h
    · rw [hm, h, e]; nlinarith
    · rw [hm, h, Nat.cast_sub hk]; push_cast; nlinarith
  have hl : (S48.splitOf k ⟨u, h0, h1⟩).left = m := rfl
  have hr : ((S48.splitOf k ⟨u, h0, h1⟩).right : ℝ) = k - 2 - m := by
    change ((k - 2 - m : ℕ) : ℝ) = _
    rw [Nat.cast_sub (min_le_right _ _), Nat.cast_sub hk, Nat.cast_ofNat]
  rw [hl, hr, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith

lemma near_ratio {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {a : ℕ → ℝ} {t c : ℝ} (hk2 : ∀ n, 2 ≤ k n)
    (h : ∀ n, |a n - t * k n| ≤ c) : Tendsto (fun n => a n / k n) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n => c / (k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1)
  have hp : (0 : ℝ) < k n := by exact_mod_cast (show 0 < k n by have := hk2 n; omega)
  have e : a n / k n - t = (a n - t * k n) / k n := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp]
  gcongr; exact h n

theorem split_converges {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hk2 : ∀ n, 2 ≤ k n) {u : unitInterval}
    (h0 : (0 : ℝ) < u) (h1 : (u : ℝ) < 1) :
    ConvergingStarts (fun n => (k n : ℝ)) (fun n => S48.splitOf (k n) u) ((u : ℝ), 1 - (u : ℝ)) :=
  ⟨fun n => Nat.one_lt_cast.2 (hk2 n), tendsto_natCast_atTop_atTop.comp hk, h0,
    sub_pos.2 h1, near_ratio hk hk2 fun n => (split_near (hk2 n) u).1,
    near_ratio hk hk2 fun n => (split_near (hk2 n) u).2⟩

end CriticalFK.P483
