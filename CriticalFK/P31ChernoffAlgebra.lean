import CriticalFK.P31Bernstein

noncomputable section

namespace CriticalFK.P31

lemma chernoff_parameter {v δ u : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ) (hu : 0 < u) :
    0 < u / (v + δ * u / 3) ∧ u / (v + δ * u / 3) * δ < 3 := by
  have hd : 0 < v + δ * u / 3 := by positivity
  refine ⟨div_pos hu hd, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith

lemma chernoff_optimum {v δ u : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ) (hu : 0 < u) :
    (u / (v + δ * u / 3)) ^ 2 * v /
      (2 * (1 - (u / (v + δ * u / 3)) * δ / 3)) -
      (u / (v + δ * u / 3)) * u = -u ^ 2 / (2 * (v + δ * u / 3)) := by
  have hd : 0 < v + δ * u / 3 := by positivity
  have hp := (chernoff_parameter hv hδ hu).2
  have he : 1 - u / (v + δ * u / 3) * δ / 3 ≠ 0 := by linarith
  field_simp
  <;> nlinarith [sq_nonneg v]

end CriticalFK.P31
