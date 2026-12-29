import CriticalFK.F14VolumeExact

namespace CriticalFK.F14
open Real Filter Set
open scoped Topology ENNReal

lemma criticalF_linear_tendsto :
    Tendsto (fun p : ℕ => criticalF p * ((p : ℝ) + 2)) atTop (𝓝 0) :=
  criticalF_linear_decay criticalF_asymptotic

lemma segmentBudget_linear_bound {p : ℕ} (hp : 1 ≤ log (p : ℝ)) :
    (segmentBudget p : ℝ) + 1 ≤ (π ^ 2 / 2 + 1) * ((p : ℝ) + 2) := by
  have ht : 0 ≤ timeUnit p := by unfold timeUnit; positivity
  have ht' : timeUnit p ≤ π ^ 2 / 2 * (p : ℝ) := by
    exact div_le_self (by positivity) hp
  have hf : (⌊timeUnit p⌋₊ : ℝ) ≤ timeUnit p := Nat.floor_le ht
  have hb : (segmentBudget p : ℝ) ≤ 1 + timeUnit p := by
    rw [segmentBudget, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  nlinarith [sq_nonneg π, Nat.cast_nonneg (α := ℝ) p]

lemma segmentBudget_weight_tendsto :
    Tendsto (fun p : ℕ => ((segmentBudget p : ℝ) + 1) * criticalF p) atTop (𝓝 0) := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  have hbound := criticalF_linear_tendsto.const_mul (π ^ 2 / 2 + 1)
  simp only [mul_zero] at hbound
  apply squeeze_zero' (Eventually.of_forall fun p => mul_nonneg (by positivity)
    (criticalF_pos partition_finite p).le) _ hbound
  filter_upwards [hl] with p hp
  calc
    _ ≤ ((π ^ 2 / 2 + 1) * ((p : ℝ) + 2)) * criticalF p :=
      mul_le_mul_of_nonneg_right (segmentBudget_linear_bound hp) (criticalF_pos partition_finite p).le
    _ = _ := by ring

lemma boundary_affine_pointed_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ,
      (q : ℝ) + 2 ≤ ε * (vertexPotential q).toReal + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (criticalF_linear_tendsto.eventually (Iio_mem_nhds hε))
  refine ⟨(N : ℝ) + 2, by positivity, ?_⟩
  intro q
  by_cases hq : N ≤ q
  · have h := (hN q hq).le
    have hf := criticalF_pos partition_finite q
    have h' : (q : ℝ) + 2 ≤ ε * (criticalF q)⁻¹ := by
      apply (le_div_iff₀ hf).mpr
      simpa only [mul_comm, ← div_eq_mul_inv] using h
    rw [vertexPotential_toReal]
    linarith
  · have hh : (q : ℝ) ≤ N := by exact_mod_cast (by omega : q ≤ N)
    have hz : 0 ≤ ε * (vertexPotential q).toReal := by positivity
    linarith

end CriticalFK.F14
