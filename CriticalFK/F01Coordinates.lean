import CriticalFK.F01Fibers

/-! Affine coordinates on triangles and their cyclic side parameterizations. -/

noncomputable section
open Set

namespace CriticalFK.F01

theorem omega_sq : omega * omega = omega - 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, omega_re, omega_im, Complex.sub_re, Complex.one_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [Complex.mul_im, omega_re, omega_im, Complex.sub_im, Complex.one_im]
    ring

/-- The affine coordinates of the whole Euclidean plane containing a face. -/
def planeCoord : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * omega
  invFun z := (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3)
  left_inv := by
    intro p
    have hs : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    apply Prod.ext <;>
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, omega_re, Complex.add_im, Complex.mul_im, omega_im,
        add_zero, zero_add] <;> field_simp <;> ring
  right_inv := by
    intro z
    have hs : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, omega_re, Complex.add_im, Complex.mul_im, omega_im,
        add_zero, zero_add] <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem planeCoord_apply (p : Triangle) : planeCoord p.val = triangleCoord p := rfl

theorem planeCoord_symm_triangleCoord (p : Triangle) :
    planeCoord.symm (triangleCoord p) = p.val := planeCoord.symm_apply_apply p.val

/-- The cyclic permutation of the three barycentric coordinates. -/
def rotateTriangle : Triangle ≃ₜ Triangle where
  toFun p := ⟨(p.val.2, 1 - p.val.1 - p.val.2), by
    obtain ⟨hu, hv, hs⟩ := p.property
    exact ⟨hv, by linarith, by linarith⟩⟩
  invFun p := ⟨(1 - p.val.1 - p.val.2, p.val.1), by
    obtain ⟨hu, hv, hs⟩ := p.property
    exact ⟨by linarith, hu, by linarith⟩⟩
  left_inv := by intro p; apply Subtype.ext; dsimp; congr 1 <;> ring
  right_inv := by intro p; apply Subtype.ext; dsimp; congr 1 <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem triangleCoord_rotate (p : Triangle) :
    triangleCoord (rotateTriangle p) = -omega * triangleCoord p + omega := by
  change (p.val.2 : ℂ) + ((1 - p.val.1 - p.val.2 : ℝ) : ℂ) * omega = _
  simp only [Complex.ofReal_sub, Complex.ofReal_one, triangleCoord]
  linear_combination (p.val.2 : ℂ) * omega_sq

theorem triangleCoord_rotate_symm (p : Triangle) :
    triangleCoord (rotateTriangle.symm p) = (omega - 1) * triangleCoord p + 1 := by
  change ((1 - p.val.1 - p.val.2 : ℝ) : ℂ) + (p.val.1 : ℂ) * omega = _
  simp only [Complex.ofReal_sub, Complex.ofReal_one, triangleCoord]
  linear_combination -(p.val.2 : ℂ) * omega_sq

/-- Reparameterize a face so that the selected oriented side is the bottom side. -/
def sideReparam : Fin 3 → Triangle ≃ₜ Triangle
  | 0 => Homeomorph.refl Triangle
  | 1 => rotateTriangle
  | 2 => rotateTriangle.symm

theorem sideReparam_edge (j : Fin 3) (t : Interval) :
    sideReparam j (edge j t) = edge 0 t := by
  fin_cases j <;> apply Subtype.ext <;>
    simp [sideReparam, rotateTriangle, edge] <;> ring

theorem sideReparam_affine (j : Fin 3) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ p, triangleCoord (sideReparam j p) = a * triangleCoord p + b := by
  fin_cases j
  · exact ⟨1, 0, norm_one, fun p => by simp [sideReparam]⟩
  · exact ⟨-omega, omega, by simpa using norm_omega, triangleCoord_rotate⟩
  · exact ⟨omega - 1, 1, norm_omega_sub_one, triangleCoord_rotate_symm⟩

theorem sideReparam_interior (j : Fin 3) (p : Triangle) :
    IsInterior (sideReparam j p) ↔ IsInterior p := by
  fin_cases j
  · rfl
  all_goals
    change (0 < _ ∧ 0 < _ ∧ _ < 1) ↔ (0 < _ ∧ 0 < _ ∧ _ < 1)
    dsimp [sideReparam, rotateTriangle]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem sideReparam_corner (j : Fin 3) (p : Triangle) :
    IsCorner (sideReparam j p) ↔ IsCorner p := by
  constructor
  · rintro ⟨k, hk⟩
    have he := (sideReparam j).symm_apply_apply p
    rw [hk] at he
    rw [← he]
    fin_cases j <;> fin_cases k <;>
      norm_num [IsCorner, Fin.exists_fin_succ, sideReparam, rotateTriangle, corner,
        Subtype.ext_iff, Prod.mk.injEq]
  · rintro ⟨k, rfl⟩
    fin_cases j <;> fin_cases k <;>
      norm_num [IsCorner, Fin.exists_fin_succ, sideReparam, rotateTriangle, corner,
        Subtype.ext_iff, Prod.mk.injEq]

theorem isOpen_interior : IsOpen {p : Triangle | IsInterior p} := by
  change IsOpen {p : Triangle | 0 < p.val.1 ∧ 0 < p.val.2 ∧ p.val.1 + p.val.2 < 1}
  exact (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
    ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).add
        (continuous_snd.comp continuous_subtype_val)) continuous_const))

theorem triangleCoord_im_nonneg (p : Triangle) : 0 ≤ (triangleCoord p).im := by
  change 0 ≤ ((p.val.1 : ℂ) + (p.val.2 : ℂ) * omega).im
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    omega_im, zero_mul, add_zero, zero_add]
  exact mul_nonneg p.property.2.1 (div_nonneg (Real.sqrt_nonneg _) (by norm_num))

theorem triangleCoord_im_eq_zero (p : Triangle) :
    (triangleCoord p).im = 0 ↔ ∃ t : Interval, p = edge 0 t := by
  constructor
  · intro h
    have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hv : p.val.2 = 0 := by
      simp only [triangleCoord, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, omega_im, zero_mul, add_zero, zero_add] at h
      nlinarith
    refine ⟨⟨p.val.1, p.property.1, ?_⟩, ?_⟩
    · linarith [p.property.2.2]
    · apply Subtype.ext
      exact Prod.ext rfl hv
  · rintro ⟨t, rfl⟩
    simp [triangleCoord, edge]

end CriticalFK.F01
