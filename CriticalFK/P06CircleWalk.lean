import CriticalFK.P06Neumann

/-! The ballot model and the oscillation model are the same pinned
Neumann field. `L = log R` converts the reference radius `R` to one. -/
noncomputable section
open MeasureTheory PositiveQMetric HigherDimLFPP QuantumZipper
open scoped RealInnerProductSpace

namespace CriticalFK.P06

theorem inner_circle_inside {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {x : ℝ}
    (hx : |x| + r ≤ 1) (hy : |x| + s ≤ 1) :
    ⟪circVec κ r (x : ℂ), circVec κ s (x : ℂ)⟫ = -Real.log (max r s) := by
  have he := neumann_semicircle_covariance hκ hr hs x x
  rw [kernelCov2] at he
  change kernelCov neumannH (foldedCircle (x : ℂ) r) (foldedCircle (x : ℂ) s) -
    kernelCov neumannH (foldedCircle (x : ℂ) r) (foldedCircle ((0 : ℝ) : ℂ) 1) -
    kernelCov neumannH (foldedCircle ((0 : ℝ) : ℂ) 1) (foldedCircle (x : ℂ) s) +
    kernelCov neumannH (foldedCircle ((0 : ℝ) : ℂ) 1) (foldedCircle ((0 : ℝ) : ℂ) 1) = _ at he
  rw [kernelCov_fc_real_sameCenter hr hs,
    kernelCov_fc_real_nested' hr (by simpa using hx),
    kernelCov_fc_real_nested hs (by simpa using hy),
    kernelCov_fc_real_sameCenter one_pos one_pos,
    max_self, Real.log_one, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← pow_two, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at he
  linarith

theorem circle_walk_covariance {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ)
    {L x : ℝ} (hx : |x| + Real.exp (-L) ≤ 1) (i j : ℕ) :
    ⟪circVec κ (Real.exp (-((i : ℝ) + L))) (x : ℂ),
      circVec κ (Real.exp (-((j : ℝ) + L))) (x : ℂ)⟫ = (min i j : ℕ) + L := by
  have hgeom : ∀ k : ℕ, |x| + Real.exp (-((k : ℝ) + L)) ≤ 1 := by
    intro k
    have he : Real.exp (-((k : ℝ) + L)) ≤ Real.exp (-L) :=
      Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  rw [inner_circle_inside hκ (Real.exp_pos _) (Real.exp_pos _) (hgeom i) (hgeom j)]
  rcases le_total i j with hij | hji
  · have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    rw [max_eq_left (Real.exp_le_exp.2 (by linarith)),
      Real.log_exp, min_eq_left hij]
    ring
  · have hjiR : (j : ℝ) ≤ i := by exact_mod_cast hji
    rw [max_eq_right (Real.exp_le_exp.2 (by linarith)),
      Real.log_exp, min_eq_right hji]
    ring

/-- A concrete decomposition into a standard walk and an independent
initial Gaussian coordinate, with its exact norm and every scale included. -/
theorem semicircle_walk_decomposition {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ)
    {L x : ℝ} (hL : 0 ≤ L) (hx : |x| + Real.exp (-L) ≤ 1) :
    ∃ (s : ℕ → WhiteNoiseIndex 2) (f : WhiteNoiseIndex 2),
      (∀ i, semicircleVector s f i =
        Real.sqrt 2 • circVec κ (Real.exp (-((i : ℝ) + L))) (x : ℂ)) ∧
      ‖f‖ = Real.sqrt (2 * L) ∧
      (∀ n, SubcriticalLimit.Mx.IsWalk s n) ∧ ∀ i, ⟪s i, f⟫ = 0 := by
  let v : ℕ → WhiteNoiseIndex 2 := fun i => circVec κ (Real.exp (-((i : ℝ) + L))) (x : ℂ)
  have hv : ∀ i j, ⟪v i, v j⟫ = (min i j : ℕ) + L := circle_walk_covariance hκ hx
  let s : ℕ → WhiteNoiseIndex 2 := fun i => v i - v 0
  let f : WhiteNoiseIndex 2 := Real.sqrt 2 • v 0
  refine ⟨s, f, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [semicircleVector, s, f, smul_sub, sub_add_cancel]
    rfl
  · have hv0 : ‖v 0‖ ^ 2 = L := by
      rw [← real_inner_self_eq_norm_sq, hv]; simp
    have hf : ‖f‖ ^ 2 = 2 * L := by
      simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hv0]
    nlinarith [norm_nonneg f, Real.sqrt_nonneg (2 * L), Real.sq_sqrt (show 0 ≤ 2 * L by positivity)]
  · intro n i hi j hj
    simp only [s, inner_sub_left, inner_sub_right, hv,
      Nat.min_zero, Nat.zero_min, Nat.cast_zero]
    ring
  · intro i
    simp only [s, f, inner_sub_left, real_inner_smul_right, hv,
      Nat.min_zero, Nat.cast_zero, zero_add, sub_self]

end CriticalFK.P06
