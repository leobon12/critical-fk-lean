import CriticalFK.F01ConePower

/-! Angular bounds and separation for the power coordinates of vertex sectors. -/

noncomputable section
open Set Complex

namespace CriticalFK.F01

theorem wedge_arg_bounds {z : ℂ} (hz : z ∈ wedge60) :
    0 ≤ z.arg ∧ z.arg ≤ Real.pi / 3 := by
  refine ⟨Complex.arg_nonneg_iff.mpr hz.1, ?_⟩
  by_cases hzero : z = 0
  · rw [hzero, Complex.arg_zero]
    positivity
  have hr := wedge_re_pos hz hzero
  have ha : z.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hr),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)⟩
  have hb : Real.pi / 3 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  apply (Real.strictMonoOn_tan.le_iff_le ha hb).mp
  rw [Complex.tan_arg, Real.tan_pi_div_three]
  exact (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hz.2)

theorem wedge_of_arg_bounds {z : ℂ} (hz : 0 ≤ z.arg ∧ z.arg ≤ Real.pi / 3) :
    z ∈ wedge60 := by
  by_cases hzero : z = 0
  · simp [hzero, wedge60]
  have him : 0 ≤ z.im := Complex.arg_nonneg_iff.mp hz.1
  have hr : 0 < z.re := by
    have h := Complex.arg_lt_pi_div_two_iff.mp (show z.arg < Real.pi / 2 by
      linarith [Real.pi_pos])
    rcases h with h | h | h
    · exact h
    · linarith
    · exact (hzero h).elim
  have ha : z.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hb : Real.pi / 3 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have ht := Real.strictMonoOn_tan.monotoneOn ha hb hz.2
  rw [Complex.tan_arg, Real.tan_pi_div_three, div_le_iff₀ hr] at ht
  exact ⟨him, by simpa [mul_comm] using ht⟩

theorem wedge_iff_arg_bounds (z : ℂ) :
    z ∈ wedge60 ↔ 0 ≤ z.arg ∧ z.arg ≤ Real.pi / 3 :=
  ⟨wedge_arg_bounds, wedge_of_arg_bounds⟩

theorem conePower_eq_zero_iff {d : ℕ} (hd : 0 < d) (k : ℕ) (z : ℂ) :
    conePower d k z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (coneRoot_ne_zero d)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))) h
  · rintro rfl
    exact conePower_zero hd k

theorem norm_eq_of_conePower_eq {d : ℕ} (hd : 0 < d) {k l : ℕ} {z w : ℂ}
    (h : conePower d k z = conePower d l w) : ‖z‖ = ‖w‖ := by
  have hn := congrArg norm h
  rw [norm_conePower, norm_conePower] at hn
  exact (Real.rpow_left_inj (norm_nonneg z) (norm_nonneg w) (coneExponent_pos hd).ne').mp hn

theorem conePower_exp {d k : ℕ} {z : ℂ} (hz : z ≠ 0) :
    conePower d k z = Complex.exp
      (Complex.log z * (coneExponent d : ℂ) -
        (k : ℂ) * ((2 * Real.pi / (d : ℝ) : ℝ) * Complex.I)) := by
  rw [conePower, coneRoot, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  congr 1
  ring

theorem conePower_eq_arg_turns {d : ℕ} (hd : 0 < d) {k l : ℕ} {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (h : conePower d k z = conePower d l w) :
    ∃ m : ℤ, z.arg - w.arg = Real.pi / 3 * ((k : ℝ) - l + d * m) := by
  rw [conePower_exp hz, conePower_exp hw] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨m, ?_⟩
  have hi := congrArg Complex.im hm
  norm_num [Complex.sub_im, Complex.mul_im, Complex.log_im, Complex.add_im,
    Complex.mul_re] at hi
  unfold coneExponent at hi
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp at hi
  nlinarith

theorem eq_real_norm_of_arg_zero {z : ℂ} (hz : z.arg = 0) : z = (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  simpa [hz] using h.symm

theorem eq_omega_mul_norm_of_arg {z : ℂ} (hz : z.arg = Real.pi / 3) :
    z = omega * (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, ← omega_exp] at h
  exact h.symm.trans (mul_comm _ _)

theorem nat_mod_eq_of_int_multiple {d k l : ℕ} {m : ℤ}
    (h : (k : ℤ) = l + d * m) : k % d = l % d := by
  have hm := congrArg (fun a : ℤ => a % d) h
  simp only [Int.add_mul_emod_self_left] at hm
  exact_mod_cast hm

/-- Equal nonzero power coordinates occur only in the same sector or on a
paired pair of boundary rays. The statement includes a one-sector cone. -/
theorem conePower_fiber {d : ℕ} (hd : 0 < d) (k l : Fin d) {z w : ℂ}
    (hz : z ∈ wedge60) (hw : w ∈ wedge60) (hzne : z ≠ 0) (hwne : w ≠ 0)
    (h : conePower d k.val z = conePower d l.val w) :
    (k = l ∧ z = w) ∨
      (k.val = (l.val + 1) % d ∧ z = omega * w ∧ w.arg = 0) ∨
      (l.val = (k.val + 1) % d ∧ w = omega * z ∧ z.arg = 0) := by
  have hn := norm_eq_of_conePower_eq hd h
  obtain ⟨m, hm⟩ := conePower_eq_arg_turns hd hzne hwne h
  have hza := wedge_arg_bounds hz
  have hwa := wedge_arg_bounds hw
  let q : ℤ := (k.val : ℤ) - l.val + d * m
  have hq : z.arg - w.arg = Real.pi / 3 * (q : ℝ) := by
    simpa [q] using hm
  have hlo : (-1 : ℝ) ≤ q := by nlinarith [Real.pi_pos]
  have hhi : (q : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
  have hloI : (-1 : ℤ) ≤ q := by exact_mod_cast hlo
  have hhiI : q ≤ 1 := by exact_mod_cast hhi
  have hcases : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases hcases with hminus | hzero | hplus
  · right; right
    have he : (l.val : ℤ) = (k.val + 1 : ℕ) + d * m := by
      dsimp [q] at hminus
      push_cast
      omega
    have hmod := nat_mod_eq_of_int_multiple he
    rw [Nat.mod_eq_of_lt l.isLt] at hmod
    have hargz : z.arg = 0 := by rw [hminus] at hq; norm_num at hq; linarith
    have hargw : w.arg = Real.pi / 3 := by rw [hminus] at hq; norm_num at hq; linarith
    refine ⟨hmod, ?_, hargz⟩
    rw [eq_omega_mul_norm_of_arg hargw, eq_real_norm_of_arg_zero hargz, hn]
  · left
    have he : (k.val : ℤ) = l.val + d * (-m) := by
      dsimp [q] at hzero
      rw [mul_neg]
      omega
    have hmod := nat_mod_eq_of_int_multiple he
    rw [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] at hmod
    refine ⟨Fin.ext hmod, Complex.ext_norm_arg hn ?_⟩
    rw [hzero, Int.cast_zero, mul_zero, sub_eq_zero] at hq
    exact hq
  · right; left
    have he : (k.val : ℤ) = (l.val + 1 : ℕ) + d * (-m) := by
      dsimp [q] at hplus
      push_cast
      rw [mul_neg]
      omega
    have hmod := nat_mod_eq_of_int_multiple he
    rw [Nat.mod_eq_of_lt k.isLt] at hmod
    have hargz : z.arg = Real.pi / 3 := by rw [hplus] at hq; norm_num at hq; linarith
    have hargw : w.arg = 0 := by rw [hplus] at hq; norm_num at hq; linarith
    refine ⟨hmod, ?_, hargw⟩
    rw [eq_omega_mul_norm_of_arg hargz, eq_real_norm_of_arg_zero hargw, hn]

end CriticalFK.F01
