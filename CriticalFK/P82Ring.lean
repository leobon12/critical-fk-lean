import CriticalFK.P82Kernel

/-! The gasket weight is the spectral integral of the reciprocal ratio `a`, and
the two one-step error bounds of U3.smooth. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P82
open S03

lemma cStar_pos : 0 < cStar := P70.units_constants.2.1
lemma X_pos : 0 < X := P70.units_constants.1

lemma gTilde_eq_tsum (h : ∀ l, diskPartition l X ≠ ⊤) {i : ℕ} (hi : 0 < i) :
    gTilde i = 2*∑' l : ℕ, (Nat.choose (i+l-1) l:ℝ)*(1/2)^(i+l)*f l := by
  have hc := cStar_pos
  have hX := X_pos
  unfold gTilde g gasketWeight
  rw [ite_eq_right hi.ne', ENNReal.toReal_mul, ENNReal.tsum_toReal_eq, ENNReal.toReal_ofNat,
    mul_left_comm, ← tsum_mul_left]
  · congr 1
    apply tsum_congr
    intro l
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hX.le,
      ENNReal.toReal_natCast, ← P70.units_constants.2.2.2.2, f, F, zpow_neg, zpow_natCast,
      mul_pow, pow_add cStar]
    field_simp
  · intro l
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (h l)

lemma ring_series {i : ℕ} (hi : 0 < i) {y : ℝ} (hy : |y| ≤ 1) :
    HasSum (fun l : ℕ => (Nat.choose (i+l-1) l:ℝ)*(1/2)^(i+l)*y^l) ((2-y)⁻¹^i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
  have hr : ‖y/2‖ < 1 := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_two]; linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left ((1/2:ℝ)^(k+1))
  have hy2 : 0 < 2-y := by linarith [(abs_le.1 hy).2]
  convert! h using 1
  · funext l
    rw [show k+1+l-1 = l+k by omega, Nat.choose_symm_add, pow_add, div_pow, div_pow, div_pow]
    simp only [one_pow]
    ring
  · rw [show 1-y/2 = (2-y)/2 by ring, div_pow, div_pow, inv_pow, one_pow]
    field_simp

/-- Summing the ring series inside the spectral integral. -/
lemma gTilde_eq (h1 : CriticalFK.S03.U3_endpoint) (h2 : CriticalFK.S03.U3_criticalDisk)
    {i : ℕ} (hi : 0 < i) : gTilde i = 2*∫ u in (0:ℝ)..1, D u*a u^i := by
  have hD : Continuous D := F10.diskDensity_continuous
  have hb : Continuous b := by unfold b; fun_prop
  let w : ℕ → ℝ := fun l => (Nat.choose (i+l-1) l:ℝ)*(1/2)^(i+l)
  have hw : ∀ l, 0 ≤ w l := fun l => by dsimp [w]; positivity
  have hs : Summable w := by
    have := (ring_series hi (y := 1) (by simp)).summable
    simpa [w] using this
  have hb1 : ∀ u ∈ Icc (0:ℝ) 1, |b u| ≤ 1 := fun u hu => (b_abs hu).trans (by linarith [hu.1])
  have hmain : HasSum (fun l => ∫ u in (0:ℝ)..1, D u*(w l*b u^l))
      (∫ u in (0:ℝ)..1, D u*a u^i) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun l u => abs (D u)*w l)
    · intro l
      exact (by fun_prop : Continuous fun u => D u*(w l*b u^l)).aestronglyMeasurable
    · intro l
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have h := hb1 u ⟨hu.1.le, hu.2⟩
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hw l)]
      have := pow_le_one₀ (n := l) (abs_nonneg _) h
      gcongr
      exact mul_le_of_le_one_right (hw l) this
    · exact Eventually.of_forall fun u _ => hs.mul_left _
    · simp only [tsum_mul_left]
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have h := (ring_series hi (hb1 u ⟨hu.1.le, hu.2⟩)).mul_left (D u)
      convert! h using 3
      unfold a b
      ring_nf
  rw [gTilde_eq_tsum (fun l => (h2.1 l).2.1) hi, ← hmain.tsum_eq]
  congr 1
  apply tsum_congr
  intro l
  rw [f_eq h1 l, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [w]
  ring

lemma f_step (h1 : CriticalFK.S03.U3_endpoint) {i : ℕ} (hi : 2 ≤ i) :
    |f (i+1)-f i| ≤ 2*K 1*log (2*(i:ℝ))/(i:ℝ)^3 := by
  have hD : Continuous D := F10.diskDensity_continuous
  have hb : Continuous b := by unfold b; fun_prop
  rw [f_eq h1, f_eq h1, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hbound : ∀ u ∈ Ioc (0:ℝ) 1, ‖D u*b u^(i+1)-D u*b u^i‖ ≤
      2*(D u*(u^1*exp (-((i:ℝ)/8*u)))) := by
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have he : D u*b u^(i+1)-D u*b u^i = D u*(b u^i*(-(π*u/2))) := by unfold b; ring
    have h3 : |b u|^i ≤ exp (-((i:ℝ)/8*u)) :=
      (pow_le_pow_left₀ (abs_nonneg _) (b_abs hu') i).trans
        (q_pow hu' (by have : (0:ℝ) ≤ i := i.cast_nonneg
                       linarith))
    rw [he, norm_mul, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (D_nonneg hu'),
      abs_of_nonneg (by have := hu.1; positivity : 0 ≤ π*u/2)]
    have h4 : π*u/2 ≤ 2*u := by nlinarith [pi_lt_four, hu.1]
    have h5 := mul_le_mul h3 h4 (by have := hu.1; positivity) (exp_pos _).le
    calc _ ≤ D u*(exp (-((i:ℝ)/8*u))*(2*u)) := mul_le_mul_of_nonneg_left h5 (D_nonneg hu')
      _ = _ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all volume hbound) ((by fun_prop : Continuous _).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (density_moment 1 hi) two_pos.le).trans (le_of_eq ?_)
  ring

lemma g_step (h1 : CriticalFK.S03.U3_endpoint) (h2 : CriticalFK.S03.U3_criticalDisk)
    {i : ℕ} (hi : 2 ≤ i) :
    |gTilde i-2*f i| ≤ 8*K 2*log (2*(i:ℝ))/(i:ℝ)^3 := by
  have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hD : Continuous D := F10.diskDensity_continuous
  have hb : Continuous b := by unfold b; fun_prop
  have ha : ContinuousOn a (Icc 0 1) := by
    unfold a
    apply ContinuousOn.inv₀ (by fun_prop)
    intro u hu
    have := hu.1
    positivity
  have hai : IntervalIntegrable (fun u => D u*a u^i) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hD.continuousOn.mul (ha.pow i)
  rw [gTilde_eq h1 h2 (by omega), f_eq h1, ← mul_sub, ← intervalIntegral.integral_sub hai
    ((by fun_prop : Continuous _).intervalIntegrable _ _), abs_mul, abs_two, ← Real.norm_eq_abs]
  have hbound : ∀ u ∈ Ioc (0:ℝ) 1, ‖D u*a u^i-D u*b u^i‖ ≤
      (4*(i:ℝ))*(D u*(u^2*exp (-((i:ℝ)/8*u)))) := by
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have h3 := abs_pow_sub_pow_le (a u) (b u) i
    have h4 : max |a u| |b u|^(i-1) ≤ exp (-((i:ℝ)/8*u)) :=
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
        (max_le (a_abs hu') (b_abs hu')) _).trans (q_pow hu' (by
          exact_mod_cast (show i ≤ 2*(i-1) by omega)))
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (D_nonneg hu')]
    calc _ ≤ D u*(4*u^2*i*exp (-((i:ℝ)/8*u))) := by
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) (D_nonneg hu')
            have := a_sub_b hu'
            gcongr
      _ = _ := by ring
  have h5 := (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all volume hbound) ((by fun_prop : Continuous _).intervalIntegrable _ _))
  rw [intervalIntegral.integral_const_mul] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left (density_moment 2 hi)
    (by positivity : 0 ≤ 4*(i:ℝ)))
  refine (mul_le_mul_of_nonneg_left h6 two_pos.le).trans (le_of_eq ?_)
  field_simp
  ring

end CriticalFK.P82
