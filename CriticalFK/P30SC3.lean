import CriticalFK.P30SC2

/-! P30: the boundary values of `scF c`, `c = exp(2iθ)`. On the arc between `exp(-iθ)` and `exp(iθ)`
the real part is constant, on the arc between `exp(iθ)` and `-exp(-iθ)` the imaginary part is. -/

noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate
namespace CriticalFK.P30

/-- The point of the circle with angle `t`. -/
def cis (t : ℝ) : ℂ := exp ((t : ℂ) * I)

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := norm_exp_ofReal_mul_I t

theorem conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  rw [cis, cis, ← exp_conj]; congr 1; simp

theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  rw [cis, cis, cis, ← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_sq (t : ℝ) : cis t ^ 2 = cis (2 * t) := by rw [pow_two, ← cis_add]; congr 1; ring

theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := exp_ofReal_mul_I_re t
theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := exp_ofReal_mul_I_im t

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem one_sub_cis (t : ℝ) : 1 - cis (2 * t) = -2 * I * (Real.sin t : ℂ) * cis t := by
  have e : -2 * I * (Real.sin t : ℂ) * cis t = ((-2 * Real.sin t : ℝ) : ℂ) * (I * cis t) := by
    rw [ofReal_mul]; push_cast; ring
  rw [e]
  apply Complex.ext
  · rw [sub_re, one_re, cis_re, Real.cos_two_mul, re_ofReal_mul, I_mul_re, cis_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [sub_im, one_im, cis_im, Real.sin_two_mul, im_ofReal_mul, I_mul_im, cis_re]
    ring

/-- The product of the two factors on the circle. -/
theorem prod_cis (θ t : ℝ) :
    (1 - cis t ^ 2 * cis (2 * θ)) * (1 - cis t ^ 2 * conj (cis (2 * θ))) =
      ((-4 * (Real.sin (t + θ) * Real.sin (t - θ)) : ℝ) : ℂ) * cis t ^ 2 := by
  have h1 : cis t ^ 2 * cis (2 * θ) = cis (2 * (t + θ)) := by
    rw [cis_sq, ← cis_add]; congr 1; ring
  have h2 : cis t ^ 2 * conj (cis (2 * θ)) = cis (2 * (t - θ)) := by
    rw [cis_sq, conj_cis, ← cis_add]; congr 1; ring
  have h3 : cis (t + θ) * cis (t - θ) = cis t ^ 2 := by
    rw [← cis_add, cis_sq]; congr 1; ring
  rw [h1, h2, one_sub_cis, one_sub_cis, ← h3]
  push_cast
  linear_combination (4 * (Complex.sin (t + θ)) * (Complex.sin (t - θ)) * cis (t + θ) *
    cis (t - θ)) * I_sq

/-- Away from the four corners both factors are nonzero. -/
theorem ne_one_of_sin {θ t : ℝ} (h : Real.sin (t + θ) * Real.sin (t - θ) ≠ 0) :
    cis t ^ 2 * cis (2 * θ) ≠ 1 ∧ cis t ^ 2 * conj (cis (2 * θ)) ≠ 1 := by
  have h1 := prod_cis θ t
  have h2 : ((-4 * (Real.sin (t + θ) * Real.sin (t - θ)) : ℝ) : ℂ) * cis t ^ 2 ≠ 0 := by
    refine mul_ne_zero (ofReal_ne_zero.2 (mul_ne_zero (by norm_num) h)) (pow_ne_zero 2 ?_)
    exact exp_ne_zero _
  rw [← h1] at h2
  exact ⟨fun e => h2 (by rw [e]; simp), fun e => h2 (by rw [e]; simp)⟩

/-- The square of the speed on the circle is real. -/
theorem speed_sq {θ t : ℝ} (h : Real.sin (t + θ) * Real.sin (t - θ) ≠ 0) :
    (den (cis (2 * θ)) (cis t) * (I * cis t)) ^ 2 =
      ((1 / (4 * (Real.sin (t + θ) * Real.sin (t - θ))) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := ne_one_of_sin h
  have hc : cis t ≠ 0 := exp_ne_zero _
  have hs : ((Real.sin (t + θ) * Real.sin (t - θ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  rw [mul_pow, den_sq h1 h2, prod_cis, mul_pow, I_sq]
  push_cast at hs ⊢
  field_simp

theorem re_zero_of_sq_neg {z : ℂ} {r : ℝ} (hr : r < 0) (h : z ^ 2 = (r : ℂ)) : z.re = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [pow_two, mul_re, ofReal_re] at h1
  rw [pow_two, mul_im, ofReal_im] at h2
  have h3 : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact h4
  · rw [h4] at h1; nlinarith [mul_self_nonneg z.re]

theorem im_zero_of_sq_pos {z : ℂ} {r : ℝ} (hr : 0 < r) (h : z ^ 2 = (r : ℂ)) : z.im = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [pow_two, mul_re, ofReal_re] at h1
  rw [pow_two, mul_im, ofReal_im] at h2
  have h3 : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [h4] at h1; nlinarith [mul_self_nonneg z.im]
  · exact h4

/-- **Boundary values.** If a real linear form `ℓ` kills the speed on an arc, it is constant there. -/
theorem const_on_arc {c : ℂ} (hc : ‖c‖ = 1) (hc' : c ≠ conj c) (ℓ : ℂ →L[ℝ] ℝ) {a b : ℝ}
    (hab : a ≤ b) (h1 : ∀ t ∈ Icc a b, cis t ^ 2 * c ≠ 1 ∧ cis t ^ 2 * conj c ≠ 1)
    (h2 : ∀ t ∈ Icc a b, ℓ (den c (cis t) * (I * cis t)) = 0) :
    ℓ (scF c (cis a)) = ℓ (scF c (cis b)) := by
  -- clamped polar coordinates
  let P : ℝ × ℝ → ℂ := fun p => ((projIcc 0 1 zero_le_one p.1 : ℝ) : ℂ) *
    cis (projIcc a b hab p.2 : ℝ)
  have hPc : Continuous P := by
    refine (continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))).mul ?_
    exact continuous_cis.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hPn : ∀ p, ‖P p‖ = (projIcc 0 1 zero_le_one p.1 : ℝ) := fun p => by
    rw [norm_mul, norm_cis, mul_one, norm_real, Real.norm_of_nonneg (projIcc 0 1 _ p.1).2.1]
  have hP1 : ∀ p, P p ^ 2 * c ≠ 1 ∧ P p ^ 2 * conj c ≠ 1 := fun p => by
    rcases lt_or_eq_of_le (projIcc 0 1 zero_le_one p.1).2.2 with h | h
    · have h' : ‖P p‖ < 1 := by rw [hPn]; exact h
      exact ⟨ne_one_of_norm_lt hc h', ne_one_of_norm_lt (by simpa using hc) h'⟩
    · have : P p = cis (projIcc a b hab p.2 : ℝ) := by
        simp only [P]; rw [h]; simp
      rw [this]; exact h1 _ (projIcc a b hab p.2).2
  let Ψ : ℝ × ℝ → ℝ := fun p => ℓ (den c (P p) * (I * P p))
  have hΨ : Continuous Ψ := by
    refine ℓ.continuous.comp ((continuous_iff_continuousAt.2 fun p => ?_).mul
      (continuous_const.mul hPc))
    exact ContinuousAt.comp (g := den c) (f := P) (continuousAt_den' hc
      (by rw [hPn]; exact (projIcc 0 1 _ p.1).2.2) (hP1 p).1 (hP1 p).2) hPc.continuousAt
  let J : ℝ → ℝ := fun r => ∫ t in a..b, Ψ (r, t)
  have hJ : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨ a b
  let D : ℝ → ℝ := fun r => ℓ (scF c ((r : ℂ) * cis b)) - ℓ (scF c ((r : ℂ) * cis a))
  have hball : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, (r : ℂ) * cis t ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun r hr t => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_cis, mul_one, norm_real,
        Real.norm_of_nonneg hr.1]; exact hr.2
  have hD : ContinuousOn D (Icc 0 1) := by
    have : ∀ t, ContinuousOn (fun r : ℝ => ℓ (scF c ((r : ℂ) * cis t))) (Icc 0 1) := fun t =>
      ℓ.continuous.comp_continuousOn ((continuousOn_scF hc hc').comp
        (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * cis t).continuousOn
        fun r hr => hball r hr t)
    exact (this b).sub (this a)
  have hEq : ∀ r ∈ Ico (0 : ℝ) 1, D r = J r := by
    intro r hr
    have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => ℓ (scF c ((r : ℂ) * cis t)))
        (Ψ (r, t)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have e1 : P (r, t) = (r : ℂ) * cis t := by
        simp only [P]; rw [projIcc_of_mem _ ⟨hr.1, hr.2.le⟩, projIcc_of_mem _ ht]
      have h3 : HasDerivAt (fun t : ℝ => (r : ℂ) * cis t) (I * ((r : ℂ) * cis t)) t := by
        have : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by
          simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
        have := (this.cexp).const_mul (r : ℂ)
        refine this.congr_deriv ?_
        simp only [cis]; ring
      have h4 : ‖(r : ℂ) * cis t‖ < 1 := by
        rw [norm_mul, norm_cis, mul_one, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
      have h5 := (hasDerivAt_scF hc h4).comp t h3
      have h6 := ℓ.hasFDerivAt.comp_hasDerivAt t h5
      simp only [Ψ, e1]; exact h6
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hΨ.comp (by fun_prop : Continuous fun t : ℝ => (r, t))).intervalIntegrable a b)
    exact this.symm
  have h1' : D 1 = J 1 := by
    have hcl : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one
    have := (show EqOn D J (Ico 0 1) from hEq)
    have h3 := this.of_subset_closure (t := Icc (0 : ℝ) 1) hD hJ.continuousOn Ico_subset_Icc_self
      (by rw [closure_Ico zero_ne_one])
    exact h3 (right_mem_Icc.2 zero_le_one)
  have h2' : J 1 = 0 := by
    have : ∀ t ∈ uIcc a b, Ψ (1, t) = 0 := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have e1 : P (1, t) = cis t := by
        simp only [P]; rw [projIcc_of_mem _ (right_mem_Icc.2 zero_le_one), projIcc_of_mem _ ht]
        simp
      simp only [Ψ, e1]; exact h2 t ht
    simp only [J]
    rw [intervalIntegral.integral_congr this]; simp
  rw [h2'] at h1'
  simp only [D, ofReal_one, one_mul] at h1'
  linarith

end CriticalFK.P30
