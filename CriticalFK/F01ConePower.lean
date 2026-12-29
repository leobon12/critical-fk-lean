import CriticalFK.F01CornerGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The power coordinates which flatten a cyclic collection of sixty-degree sectors. -/

noncomputable section
open Set Complex

namespace CriticalFK.F01

theorem omega_ne_zero : omega ≠ 0 := by
  intro h
  have := norm_omega
  rw [h, norm_zero] at this
  norm_num at this

theorem omega_exp : omega = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  apply Complex.ext <;>
    simp [omega_re, omega_im, Complex.exp_re, Complex.exp_im,
      Real.cos_pi_div_three, Real.sin_pi_div_three]

theorem log_omega : Complex.log omega = (Real.pi / 3 : ℝ) * Complex.I := by
  rw [omega_exp]
  apply Complex.log_exp <;> simp only [Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

def coneExponent (d : ℕ) : ℝ := 6 / (d : ℝ)

theorem coneExponent_pos {d : ℕ} (hd : 0 < d) : 0 < coneExponent d := by
  unfold coneExponent
  positivity

def coneRoot (d : ℕ) : ℂ := Complex.exp ((2 * Real.pi / (d : ℝ) : ℝ) * Complex.I)

theorem coneRoot_ne_zero (d : ℕ) : coneRoot d ≠ 0 := Complex.exp_ne_zero _

theorem norm_coneRoot (d : ℕ) : ‖coneRoot d‖ = 1 := by
  simp [coneRoot, Complex.norm_exp]

theorem coneRoot_pow {d : ℕ} (hd : 0 < d) : coneRoot d ^ d = 1 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [coneRoot, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 1
  push_cast
  field_simp

theorem omega_cpow_coneExponent (d : ℕ) :
    omega ^ (coneExponent d : ℂ) = coneRoot d := by
  rw [Complex.cpow_def_of_ne_zero omega_ne_zero, log_omega]
  unfold coneRoot coneExponent
  congr 1
  push_cast
  ring

def conePower (d k : ℕ) (z : ℂ) : ℂ :=
  (coneRoot d)⁻¹ ^ k * z ^ (coneExponent d : ℂ)

theorem conePower_zero {d : ℕ} (hd : 0 < d) (k : ℕ) : conePower d k 0 = 0 := by
  have he : (coneExponent d : ℂ) ≠ 0 := by
    exact_mod_cast (coneExponent_pos hd).ne'
  simp [conePower, Complex.zero_cpow he]

theorem norm_conePower (d k : ℕ) (z : ℂ) :
    ‖conePower d k z‖ = ‖z‖ ^ coneExponent d := by
  simp [conePower, norm_pow, norm_inv, norm_coneRoot,
    Complex.norm_cpow_real]

theorem wedge_re_nonneg {z : ℂ} (hz : z ∈ wedge60) : 0 ≤ z.re := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have := hz.1
  have := hz.2
  nlinarith

theorem wedge_re_pos {z : ℂ} (hz : z ∈ wedge60) (hne : z ≠ 0) : 0 < z.re := by
  have hr := wedge_re_nonneg hz
  by_contra h
  have hre : z.re = 0 := le_antisymm (not_lt.mp h) hr
  have him : z.im = 0 := by have := hz.1; have := hz.2; rw [hre] at *; linarith
  exact hne (Complex.ext (by simpa using hre) (by simpa using him))

theorem continuousAt_conePower {d : ℕ} (hd : 0 < d) (k : ℕ) {z : ℂ}
    (hz : z ∈ wedge60) : ContinuousAt (conePower d k) z := by
  apply ContinuousAt.const_mul
  exact Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (wedge_re_nonneg hz)) (by simpa using coneExponent_pos hd)

theorem differentiableAt_conePower (d k : ℕ) {z : ℂ} (hz : z ∈ wedge60)
    (hne : z ≠ 0) : DifferentiableAt ℂ (conePower d k) z := by
  apply DifferentiableAt.const_mul
  exact differentiableAt_id.cpow_const (Or.inl (wedge_re_pos hz hne))

theorem omega_mul_real_cpow {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (omega * (t : ℂ)) ^ (coneExponent d : ℂ) =
      coneRoot d * (t : ℂ) ^ (coneExponent d : ℂ) := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    have hn : (coneExponent d : ℂ) ≠ 0 := by
      exact_mod_cast (coneExponent_pos hd).ne'
    simp [Complex.zero_cpow hn]
  · have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero omega_ne_zero hn),
      Complex.log_mul_ofReal t ht omega omega_ne_zero, add_mul, Complex.exp_add,
      ← omega_cpow_coneExponent d, Complex.cpow_def_of_ne_zero omega_ne_zero,
      Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log ht.le]
    exact mul_comm _ _

theorem conePower_ray_next {d : ℕ} (hd : 0 < d) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    conePower d (k + 1) (omega * (t : ℂ)) = conePower d k (t : ℂ) := by
  unfold conePower
  rw [omega_mul_real_cpow hd ht, pow_succ]
  have hn := coneRoot_ne_zero d
  field_simp

theorem conePower_periodic {d : ℕ} (hd : 0 < d) (k : ℕ) (z : ℂ) :
    conePower d (k + d) z = conePower d k z := by
  simp [conePower, pow_add, inv_pow, coneRoot_pow hd]

theorem conePower_mod {d : ℕ} (hd : 0 < d) (k : ℕ) (z : ℂ) :
    conePower d (k % d) z = conePower d k z := by
  have hp : (coneRoot d)⁻¹ ^ d = 1 := by rw [inv_pow, coneRoot_pow hd, inv_one]
  conv_rhs => rw [← Nat.mod_add_div k d]
  simp only [conePower, pow_add, pow_mul, hp, one_pow, mul_one]

theorem conePower_ray_next_mod {d : ℕ} (hd : 0 < d) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    conePower d ((k + 1) % d) (omega * (t : ℂ)) = conePower d k (t : ℂ) := by
  rw [conePower_mod hd, conePower_ray_next hd k ht]

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

/-- Power coordinates agree on the two descriptions of every outgoing ray. -/
theorem conePower_paired_ray (s : Fin n × Fin 3) (k : Fin (P.vertexDegree s))
    (t : Interval) :
    conePower (P.vertexDegree s) (P.nextVertexIndex s k).val
      (triangleCoord (sideReparam (P.vertexCorner s (P.nextVertexIndex s k)).2
        (edge (P.pair (P.vertexCorner s k)).2 (reverseParam t)))) =
    conePower (P.vertexDegree s) k.val
      (triangleCoord (sideReparam (P.vertexCorner s k).2
        (edge (P.vertexCorner s k).2 t))) := by
  rw [P.vertexCorner_next, P.vertexPerm_apply, incoming_sideCoord,
    triangleCoord_sideReparam_edge]
  exact conePower_ray_next_mod (P.vertexDegree_pos s) k.val t.property.1

end SidePairing

end CriticalFK.F01
