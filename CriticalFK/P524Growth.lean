import CriticalFK.I01StatementsMetric
import CriticalFK.I01StatementsOrdinaryQuantiles
import CriticalFK.P381Growth

/-! The deterministic conclusion of the actual three-test bootstrap. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P524

/-- Shift the backward tests to the forward indices used by U9.6d. -/
theorem forward_tests {a : ℕ → ℝ} {τ : ℕ → MeasureTheory.Measure ℝ≥0∞}
    {ε σ M d slack : ℝ} {m J : ℕ} (ha : ∀ j, 0 < a j)
    (hM : 1 < M) (hm : 0 < m)
    (h : ∀ j ≥ J, S18.ScaleTest a τ ε σ M d slack m j) :
    ∀ j ≥ J, a j / a (j + 1) ≤ M ∧
      a j / a (j + m) ≤ (2 : ℝ) ^ (-σ * m) := by
  intro j hj
  have h₁ := (h (j + 1) (by omega)).2.2.1
  have h₂ := (h (j + m) (by omega)).2.2.2.2.1
  simp only [Nat.add_sub_cancel] at h₁ h₂
  constructor
  · have hM0 : 0 < M := lt_trans zero_lt_one hM
    rw [lt_div_iff₀ (ha _), inv_mul_lt_iff₀ hM0] at h₁
    exact (div_le_iff₀ (ha _)).2 h₁.le
  · exact h₂.le

/-- The fixed Palm winding quantiles satisfy the all-scale power bound. -/
theorem E9_13_actual_of (h : I01.U9_6c) : I01.E9_13_actual := by
  intro ξ D hD
  have hξ : 0 < ξ.val := ξ.property
  obtain ⟨M, d, slack, hM, hd, hs, hse, ht⟩ :=
    h I01.fixedLevels I01.fixedLevels_positive ξ D hD
  have ha : ∀ j, 0 < I01.A j := fun j => S18.A_pos ..
  have hp (σ : ℝ) (hσ : 0 < σ) (hσξ : σ < ξ.val) :
      (∃ K : ℝ, 0 < K ∧ ∀ P' P : ℝ, 1 ≤ P' → P' ≤ P →
        S18.scale I01.A P' / S18.scale I01.A P ≤ K * (P' / P) ^ σ) ∧
      Tendsto (S18.scale I01.A) atTop atTop := by
    obtain ⟨m, J, hm, htest⟩ := ht σ hσ hσξ
    exact P381.E9_13_of I01.A σ ha hσ
      (P381.U9_6d_of I01.A σ M m J ha hσ hM hm
        (forward_tests ha hM hm htest)).1
  exact ⟨fun σ hσ hσξ => (hp σ hσ hσξ).1,
    (hp (ξ.val / 2) (by linarith) (by linarith)).2⟩

#print axioms E9_13_actual_of

end CriticalFK.P524
