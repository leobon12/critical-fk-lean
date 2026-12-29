import CriticalFK.P703Plan
import CriticalFK.P1388Homotopy
import CriticalFK.P1388Log

/-! P1388: complex conjugation of the sphere is not homotopic to the identity (`CriticalFK.P703.Gap7`).
To a point p of the sphere belongs the orthogonal projection `proj p` of ℂ² to the line p = [x : y], x / y = p.
The disk covers the sphere by `cover z = z / (1 - |z|)`, the circle going to ∞. A homotopy H gives, for every t, a
continuous field Φ of nonzero vectors with Φ z on the line H_t (cover z) and Φ z = z Φ 1 on the circle: start with
`(z, 1 - |z|)` and project from one line to a near one; the set of good t is open and closed. For the conjugation the
function z Φ₁ + (1 - |z|) Φ₂ has no zero and is c z² on the circle, but it has a continuous logarithm. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P1388

theorem conj_infty : P703.conjSphere OnePoint.infty = OnePoint.infty := rfl
theorem conj_coe (z : ℂ) : P703.conjSphere (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := rfl

theorem not_good_conj : ¬ Good P703.conjSphere := by
  rintro ⟨Φ, h1, h2, h3, h4⟩
  refine no_double (fun z => z * (Φ z).1 + wt z * (Φ z).2) (by have := cont_wt; fun_prop)
    (fun z hz => ?_) (fun z hz => ?_)
  · have h := h3 z
    by_cases hn : ‖z‖ < 1
    · have hr : ((1 - ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hn).ne'
      have hw : wt z = 1 - ‖z‖ := max_eq_left (sub_pos.2 hn).le
      rw [cover_in hn, conj_coe, proj_coe, Complex.conj_conj] at h
      rw [hw] at hz
      have k : z / ((1 - ‖z‖ : ℝ) : ℂ) * (Φ z).1 + (Φ z).2 = 0 := by
        field_simp; linear_combination hz
      rw [k, zero_div, mul_zero] at h
      exact h2 z h.symm
    · have hw : wt z = 0 := max_eq_right (by linarith)
      rw [cover_out hn, conj_infty, proj_infty] at h
      have hz0 : z ≠ 0 := by rintro rfl; simp at hn
      have k : (Φ z).1 = 0 := by simpa [hw, hz0] using hz
      rw [k] at h
      exact h2 z h.symm
  · have hw : wt z = 0 := by simp [wt, hz]
    have hw1 : wt 1 = 0 := by simp [wt]
    simp only [hw, hw1, h4 z hz, Prod.smul_fst, smul_eq_mul]
    push_cast; ring

theorem Gap7_of : CriticalFK.P703.Gap7 := by
  rintro ⟨H⟩
  have h : Good (ContinuousMap.id ST1.Sphere) := good_id
  have h' := good_homotopy H h
  exact not_good_conj h'

end CriticalFK.P1388

#print axioms CriticalFK.P1388.Gap7_of
