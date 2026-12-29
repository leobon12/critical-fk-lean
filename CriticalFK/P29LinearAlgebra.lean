import CriticalFK.P29Jacobian
import Mathlib.Analysis.InnerProductSpace.NormDet

noncomputable section
open Set MeasureTheory Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace CriticalFK.P29

/-- In dimension two, the product of the two singular values is the absolute
Jacobian in the paper's real coordinate convention. -/
theorem abs_det_eq_singularValues (A : ℂ →L[ℝ] ℂ) :
    |(S16.differentialMatrix A).det| =
      A.toLinearMap.singularValues 0 * A.toLinearMap.singularValues 1 := by
  rw [differentialMatrix_det]
  change |A.toLinearMap.det| = _
  rw [← A.toLinearMap.normDet_eq_abs_det, A.toLinearMap.normDet_eq_prod_singularValues,
    Complex.finrank_real_complex]
  simp [Finset.prod_range_succ]

/-- A concrete orthonormal basis attaining both singular values. -/
theorem exists_singular_basis (A : ℂ →L[ℝ] ℂ) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ ℂ,
      (∀ i : Fin 2, ‖A (b i)‖ = A.toLinearMap.singularValues i) ∧
      (∀ x : ℂ, ‖A x‖ ^ 2 =
        ⟪b 0, x⟫ ^ 2 * A.toLinearMap.singularValues 0 ^ 2 +
        ⟪b 1, x⟫ ^ 2 * A.toLinearMap.singularValues 1 ^ 2) := by
  let T := A.toLinearMap
  let B := T.adjoint ∘ₗ T
  have hB : B.IsSymmetric := T.isSymmetric_adjoint_comp_self
  let b := hB.eigenvectorBasis Complex.finrank_real_complex
  have heig (i : Fin 2) : B (b i) = T.singularValues i ^ 2 • b i := by
    rw [T.sq_singularValues_fin Complex.finrank_real_complex i]
    exact hB.apply_eigenvectorBasis Complex.finrank_real_complex i
  have hin (x : ℂ) (i : Fin 2) :
      ⟪b i, B x⟫ = T.singularValues i ^ 2 * ⟪b i, x⟫ := by
    rw [← hB (b i) x, heig, real_inner_smul_left]
  have hquad (x : ℂ) : ‖A x‖ ^ 2 =
      ⟪b 0, x⟫ ^ 2 * T.singularValues 0 ^ 2 +
      ⟪b 1, x⟫ ^ 2 * T.singularValues 1 ^ 2 := by
    calc
      ‖A x‖ ^ 2 = ⟪x, B x⟫ := by
        simp [B, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, T]
      _ = ∑ i : Fin 2, ⟪x, b i⟫ * ⟪b i, B x⟫ :=
        (b.sum_inner_mul_inner x (B x)).symm
      _ = _ := by
        simp only [hin, Fin.sum_univ_two, real_inner_comm x, Fin.val_zero, Fin.val_one]
        ring
  refine ⟨b, ?_, hquad⟩
  intro i
  have hsq : ‖A (b i)‖ ^ 2 = T.singularValues i ^ 2 := by
    calc
      ‖A (b i)‖ ^ 2 = ⟪b i, B (b i)⟫ := by
        simp [B, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, T]
      _ = _ := by rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.norm_eq_one, one_pow, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp hsq

theorem opNorm_eq_first_singularValue (A : ℂ →L[ℝ] ℂ) :
    ‖A‖ = A.toLinearMap.singularValues 0 := by
  obtain ⟨b, hb, hquad⟩ := exists_singular_basis A
  apply le_antisymm
  · apply A.opNorm_le_bound (A.toLinearMap.singularValues_nonneg 0)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (A.toLinearMap.singularValues_nonneg 0) (norm_nonneg x))
    have hs := A.toLinearMap.singularValues_antitone (show 0 ≤ 1 by decide)
    have hs' : A.toLinearMap.singularValues 1 ^ 2 ≤
        A.toLinearMap.singularValues 0 ^ 2 :=
      pow_le_pow_left₀ (A.toLinearMap.singularValues_nonneg 1) hs 2
    have hsum := b.sum_sq_inner_right x
    simp only [Fin.sum_univ_two] at hsum
    rw [hquad]
    nlinarith [mul_nonneg (sq_nonneg ⟪b 1, x⟫) (sub_nonneg.mpr hs')]
  · have hb0 : ‖A (b 0)‖ = A.toLinearMap.singularValues 0 := by simpa using hb 0
    rw [← hb0]
    simpa [b.norm_eq_one] using A.le_opNorm (b 0)

/-- The exact two-dimensional algebraic implication used after the metric
argument. It also covers the zero differential and singular differentials. -/
theorem opNorm_sq_le_mul_abs_det (A : ℂ →L[ℝ] ℂ) {C : ℝ}
    (h : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖A u‖ ≤ C * ‖A v‖) :
    ‖A‖ ^ 2 ≤ C * |(S16.differentialMatrix A).det| := by
  obtain ⟨b, hb, _⟩ := exists_singular_basis A
  have h01 := h (b 0) (b 1) (b.norm_eq_one 0) (b.norm_eq_one 1)
  rw [hb 0, hb 1] at h01
  norm_num only [Fin.val_zero, Fin.val_one] at h01
  rw [opNorm_eq_first_singularValue, abs_det_eq_singularValues]
  nlinarith [mul_nonneg (A.toLinearMap.singularValues_nonneg 0)
    (sub_nonneg.mpr h01)]

end CriticalFK.P29
