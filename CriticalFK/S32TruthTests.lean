import CriticalFK.S32Assembly

/-! Executable truth tests for the dimension and normalization changes.
The analytic statements are propositions here; these elementary tests
and the assembly are ordinary kernel-checked proofs. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S32

theorem criticalExponent_pos : 0 < criticalExponent := Real.sqrt_pos.mpr (by norm_num)
theorem criticalExponent_sq : criticalExponent ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem gapMax_mem : gapMax ∈ Ioc (0 : ℝ) 1 := by
  have h := criticalExponent_sq
  have hp := criticalExponent_pos
  constructor
  · exact div_pos hp (by norm_num)
  · dsimp [gapMax]
    nlinarith

/-- The smaller line gap interval can use the exact S31 Brownian statements. -/
theorem gapRange_subset : Icc (0 : ℝ) gapMax ⊆ Icc (0 : ℝ) 1 := by
  intro δ hδ
  exact ⟨hδ.1, hδ.2.trans gapMax_mem.2⟩

theorem exponent_lower_bound {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) gapMax) :
    (1 / 2 : ℝ) < criticalExponent - δ := by
  have h := criticalExponent_sq
  have hp := criticalExponent_pos
  have ha : 1 < criticalExponent := by
    by_contra hn
    have hm := mul_nonneg (sub_nonneg.mpr (not_lt.mp hn))
      (show 0 ≤ 1 + criticalExponent by linarith)
    nlinarith
  have hd := hδ.2
  dsimp [gapMax] at hd
  linarith

/-- The cancellation with line-shell volume uses exp(u), not exp(2u). -/
theorem suppression_exponent (δ : ℝ) :
    criticalExponent * (criticalExponent - δ) - (criticalExponent - δ) ^ 2 / 2 =
      1 - δ ^ 2 / 2 := by
  nlinarith [criticalExponent_sq]

theorem tilt_reversal (α δ : ℝ) (h : α + δ = criticalExponent) :
    (α + 2 * δ) ^ 2 / 2 - α ^ 2 / 2 = 2 * criticalExponent * δ := by
  rw [← h]
  ring

theorem boundary_gap (γ : ℝ) :
    2 - γ = criticalExponent * (criticalExponent - γ / criticalExponent) := by
  have hn := ne_of_gt criticalExponent_pos
  field_simp
  nlinarith [criticalExponent_sq]

/-- Exactly the variance exponent of the radius-normalized boundary chaos. -/
theorem boundary_variance_exponent (γ : ℝ) :
    (γ / criticalExponent) ^ 2 / 2 = γ ^ 2 / 4 := by
  rw [div_pow, criticalExponent_sq]
  ring

/-- Critical finite-scale derivative coefficient, before spatial integration. -/
theorem boundary_derivative_coefficient (T B : ℝ) :
    2 * T - criticalExponent * B = criticalExponent * (criticalExponent * T - B) := by
  calc
    2 * T - criticalExponent * B = criticalExponent ^ 2 * T - criticalExponent * B := by
      rw [criticalExponent_sq]
    _ = criticalExponent * (criticalExponent * T - B) := by ring

/-- mu/δ tends to 2D', so mu/(2-gamma) tends to √2D', coefficient one
relative to the boundary derivative in the preceding identity. -/
theorem boundary_constant_one (D : ℝ) :
    2 * D / criticalExponent = criticalExponent * D := by
  apply (div_eq_iff (ne_of_gt criticalExponent_pos)).2
  calc
    2 * D = criticalExponent ^ 2 * D := by rw [criticalExponent_sq]
    _ = criticalExponent * D * criticalExponent := by ring

theorem critical_weight (R : ℝ) : weight 0 R = 2 * R := by simp [S31.weight]
theorem zero_weight (δ : ℝ) : weight δ 0 = 0 := by simp [S31.weight]

theorem mass_zero_test {U : Window} (N : Fld U → ℝ → ℝ) (h : Fld U) :
    mass (fun _ => 0) N h = 0 := by simp [mass, Kernel.mass]

theorem empty_ceiling {U : Window} (t₀ b : ℝ) :
    ceiling (U := U) ∅ t₀ b = univ := by ext h; simp [ceiling, Kernel.ceiling]

theorem scaling_positive {r : ℝ} (hr : 0 < r) : 0 < r ^ 2 := sq_pos_of_pos hr

end CriticalFK.S32
