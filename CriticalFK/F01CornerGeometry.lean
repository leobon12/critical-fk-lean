import CriticalFK.F01Sectors
import CriticalFK.F01VertexLinks

/-! Small circular sectors at the corners of an equilateral triangle. -/

noncomputable section
open Set Metric

namespace CriticalFK.F01

theorem sideReparam_corner_self (j : Fin 3) : sideReparam j (corner j) = corner 0 := by
  have h := sideReparam_edge j ⟨0, by norm_num⟩
  simpa only [edge_zero] using h

theorem sideCoord_dist_corner (j : Fin 3) (p : Triangle) :
    ‖triangleCoord (sideReparam j p)‖ = dist (triangleCoord p) (triangleCoord (corner j)) := by
  obtain ⟨a, b, ha, hab⟩ := sideReparam_affine j
  calc
    ‖triangleCoord (sideReparam j p)‖ =
        ‖triangleCoord (sideReparam j p) - triangleCoord (sideReparam j (corner j))‖ := by
          rw [sideReparam_corner_self, triangleCoord_corner_zero, sub_zero]
    _ = ‖a * (triangleCoord p - triangleCoord (corner j))‖ := by
          rw [hab, hab]
          congr 1
          ring
    _ = dist (triangleCoord p) (triangleCoord (corner j)) := by
          rw [norm_mul, ha, one_mul, dist_eq_norm]

theorem small_corner_sectors_disjoint {i j : Fin 3} (hij : i ≠ j) {r : ℝ} (hr : 2 * r < 1)
    (p : Triangle) (hi : ‖triangleCoord (sideReparam i p)‖ ≤ r)
    (hj : ‖triangleCoord (sideReparam j p)‖ ≤ r) : False := by
  have htri := dist_triangle (triangleCoord (corner i)) (triangleCoord p)
    (triangleCoord (corner j))
  rw [equilateral i j hij, dist_comm (triangleCoord (corner i)),
    ← sideCoord_dist_corner i p, ← sideCoord_dist_corner j p] at htri
  linarith

/-- The closed angular sector between the positive real axis and `omega`. -/
def wedge60 : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ Real.sqrt 3 * z.re}

theorem isClosed_wedge60 : IsClosed wedge60 :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le Complex.continuous_im (continuous_const.mul Complex.continuous_re))

theorem planeCoord_wedge_iff (p : ℝ × ℝ) :
    planeCoord p ∈ wedge60 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  change 0 ≤ ((p.1 : ℂ) + (p.2 : ℂ) * omega).im ∧
    ((p.1 : ℂ) + (p.2 : ℂ) * omega).im ≤
      Real.sqrt 3 * ((p.1 : ℂ) + (p.2 : ℂ) * omega).re ↔ _
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, omega_re, Complex.add_im, Complex.mul_im, omega_im,
    add_zero, zero_add]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem triangleCoord_mem_wedge (p : Triangle) : triangleCoord p ∈ wedge60 :=
  (planeCoord_wedge_iff p.val).mpr ⟨p.property.1, p.property.2.1⟩

theorem barycentric_sum_le_norm (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    p.1 + p.2 ≤ 2 * ‖planeCoord p‖ := by
  have h := Complex.re_le_norm (planeCoord p)
  have hre : (planeCoord p).re = p.1 + p.2 / 2 := by
    change ((p.1 : ℂ) + (p.2 : ℂ) * omega).re = _
    simp [omega_re]
    ring
  rw [hre] at h
  linarith

def WedgeDisk (r : ℝ) : Set ℂ := wedge60 ∩ closedBall 0 r

theorem isCompact_wedgeDisk (r : ℝ) : IsCompact (WedgeDisk r) :=
  (isCompact_closedBall 0 r).inter_left isClosed_wedge60

theorem wedge_inverse_in_triangle {r : ℝ} (hr : r ≤ 1 / 2) {z : ℂ} (hz : z ∈ WedgeDisk r) :
    planeCoord.symm z ∈ triangleSet := by
  have hp := (planeCoord_wedge_iff (planeCoord.symm z)).mp (by simpa using hz.1)
  have hn : ‖z‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hz.2
  have hsum := barycentric_sum_le_norm (planeCoord.symm z) hp.1
  rw [planeCoord.apply_symm_apply] at hsum
  exact ⟨hp.1, hp.2, by linarith⟩

abbrev CornerSlice (r : ℝ) := {p : Triangle // ‖triangleCoord p‖ ≤ r}

/-- A small closed corner in the face is the literal circular sector of angle π/3. -/
def cornerSliceEquiv (r : ℝ) (hr : r ≤ 1 / 2) : CornerSlice r ≃ₜ WedgeDisk r where
  toFun p := ⟨triangleCoord p.val, triangleCoord_mem_wedge p.val,
    by simpa only [mem_closedBall_zero_iff] using p.property⟩
  invFun z := ⟨⟨planeCoord.symm z.val, wedge_inverse_in_triangle hr z.property⟩, by
    change ‖planeCoord (planeCoord.symm z.val)‖ ≤ r
    rw [planeCoord.apply_symm_apply]
    simpa only [mem_closedBall_zero_iff] using z.property.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact planeCoord_symm_triangleCoord p.val
  right_inv z := by
    apply Subtype.ext
    exact planeCoord.apply_symm_apply z.val
  continuous_toFun := (triangleCoord_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (planeCoord.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Crossing the outgoing side places the paired point on the incoming ray of
the next corner, with the same distance from the common vertex. -/
theorem incoming_sideCoord (j : Fin 3) (t : Interval) :
    triangleCoord (sideReparam (j + 1) (edge j (reverseParam t))) = omega * (t.val : ℂ) := by
  fin_cases j <;>
    simp [sideReparam, rotateTriangle, Homeomorph.refl, edge, reverseParam, triangleCoord] <;> ring

theorem incoming_sideCoord_norm (j : Fin 3) (t : Interval) :
    ‖triangleCoord (sideReparam (j + 1) (edge j (reverseParam t)))‖ = t.val := by
  rw [incoming_sideCoord, norm_mul, norm_omega, one_mul, Complex.norm_real,
    Real.norm_of_nonneg t.property.1]

end CriticalFK.F01
