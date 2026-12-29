import CriticalFK.P1911Picture

/-! P1911: **the Palm weight of a large loop** in units of `unitWeight` is at most s^5 exp(-s-1/s) in the limit (`ratio_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open I01 P1836

theorem scale_large : Tendsto unitScale atTop atTop := by
  refine tendsto_atTop_mono (fun n => le_max_right _ _) ?_
  exact P70.B_tendsto.comp (tendsto_add_atTop_nat 1)

theorem unit_pos (k : ℕ) : unitWeight k ≠ 0 ∧ unitWeight k ≠ ⊤ :=
  ⟨(ENNReal.ofReal_pos.2 (common_pos (one_lt_two.trans_le (le_max_left _ _)) k)).ne', ENNReal.ofReal_ne_top⟩

/-- The weight of a loop in units. -/
theorem loop_units (k : ℕ) (c : ST1.F (ST4.size k)) (L : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) :
    loopSum k (unitScale k) c L / unitWeight k =
      ENNReal.ofReal (heft (unitScale k) (S03.bluePerimeter (ST1.representative c) L) (S03.redPerimeter (ST1.representative c) L)) := by
  have hP : 1 < unitScale k := one_lt_two.trans_le (le_max_left _ _)
  have h1 : loopSum k (unitScale k) c L = ENNReal.ofReal (common (unitScale k) k *
      heft (unitScale k) (S03.bluePerimeter (ST1.representative c) L) (S03.redPerimeter (ST1.representative c) L)) := by
    refine Eq.trans ?_ (loop_mass hP (⟨k, c, ST1.cornerMarks _⟩ : P704.Bare) L)
    unfold loopSum
    rw [Finset.sum_filter]
    rfl
  obtain ⟨u0, u1⟩ := unit_pos k
  rw [h1, ENNReal.ofReal_mul (common_pos hP k).le, mul_comm]
  exact ENNReal.mul_div_cancel_right u0 u1

/-- **The weight of a loop of length s is at most `lengthWeight s` in the limit.** -/
theorem ratio_limit {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {b r : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hb : Tendsto (fun j => (b j : ℝ) / unitScale (k j)) atTop (𝓝 s)) (hr : Tendsto (fun j => (r j : ℝ) / unitScale (k j)) atTop (𝓝 s)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (P1816.shape.weight s)) ∧ ∀ j, heft (unitScale (k j)) (b j) (r j) ≤ u j := by
  let r' : ℕ → ℕ := fun j => if S03.centralWindow (b j) (r j) then r j else b j
  have hw : ∀ j, S03.centralWindow (b j) (r' j) := fun j => by
    by_cases h : S03.centralWindow (b j) (r j)
    · simp [r', h]
    · simp only [r', h, ite_false]
      simp [S03.centralWindow]; positivity
  have hr' : Tendsto (fun j => (r' j : ℝ) / unitScale (k j)) atTop (𝓝 s) := by
    rw [Metric.tendsto_nhds] at hb hr ⊢
    intro ε hε
    filter_upwards [hb ε hε, hr ε hε] with j h1 h2
    by_cases h : S03.centralWindow (b j) (r j) <;> simp only [r', h, ite_true, ite_false] <;> assumption
  refine ⟨_, heft_limit (scale_large.comp hk) hs hb hr' (Eventually.of_forall hw), fun j => ?_⟩
  by_cases h : S03.centralWindow (b j) (r j)
  · simp [r', h]
  · have : heft (unitScale (k j)) (b j) (r j) = 0 := by simp [heft, h]
    rw [this]
    exact heft_nonneg (by have := le_max_left (2 : ℝ) (S03.B (k j + 1)); change 0 ≤ max _ _; linarith) _ _

end CriticalFK.P1911
