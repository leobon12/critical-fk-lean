import CriticalFK.P76Admissibility

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.P76
open S03

lemma critical_F_eq (p : ℕ) : F p X = cStar^p*f p := by
  have hc : cStar ≠ 0 := by unfold cStar F03.cStar; positivity
  simp only [f, zpow_neg, zpow_natCast]
  field_simp

lemma subcritical_uniform_moment_bound (h : CriticalFK.S03.U3_criticalDisk) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) (x : ℝ), x ≤ X → F p x ≤ C*cStar^p := by
  obtain ⟨C, hC⟩ := h.2.2.2
  have hc : 0 < cStar := by unfold cStar F03.cStar; positivity
  refine ⟨C, (h.1 0).2.2.trans_le (hC 0), ?_⟩
  intro p x hx
  calc
    F p x ≤ F p X := subcritical_F_le h p hx
    _ = cStar^p*f p := critical_F_eq p
    _ ≤ cStar^p*C := mul_le_mul_of_nonneg_left (hC p) (pow_nonneg hc.le p)
    _ = C*cStar^p := mul_comm _ _

/-- Positive mass arbitrarily near the right endpoint determines its bound
from even moments. No identification of a candidate density is assumed here. -/
lemma endpoint_le_of_even_moments_bound {a b R C : ℝ} {ρ : ℝ → ℝ}
    (ha : a ≤ 0) (hR : 0 < R)
    (hc : ContinuousOn ρ (Icc a b))
    (hn : ∀ y ∈ Icc a b, 0 ≤ ρ y)
    (hp : ∀ y ∈ Ioo a b, 0 < ρ y)
    (hm : ∀ n : ℕ, (∫ y in a..b, y^(2*n)*ρ y) ≤ C*R^(2*n)) : b ≤ R := by
  by_contra h
  have hRb : R < b := lt_of_not_ge h
  let d := (R+b)/2
  let e := (d+b)/2
  have hRd : R < d := by dsimp [d]; linarith
  have hde : d < e := by dsimp [e, d]; linarith
  have heb : e < b := by dsimp [e, d]; linarith
  have hd : 0 < d := hR.trans hRd
  have had : a < d := ha.trans_lt hd
  have hsub : Icc d e ⊆ Icc a b := Icc_subset_Icc had.le heb.le
  have hρ := hc.mono hsub
  have hmpos : 0 < ∫ y in d..e, ρ y := by
    apply intervalIntegral.integral_pos hde hρ
    · intro y hy
      exact hn y (hsub ⟨hy.1.le, hy.2⟩)
    · exact ⟨d, ⟨le_rfl, hde.le⟩, hp d ⟨had, hde.trans heb⟩⟩
  have hsmall (n : ℕ) :
      d^(2*n)*(∫ y in d..e, ρ y) ≤ C*R^(2*n) := by
    have hi : IntervalIntegrable (fun y => y^(2*n)*ρ y) volume a b :=
      ((continuousOn_id.pow (2*n)).mul hc).intervalIntegrable_of_Icc (had.trans (hde.trans heb)).le
    have hi' := hi.mono_set (by
      rw [uIcc_of_le hde.le, uIcc_of_le (had.trans (hde.trans heb)).le]
      exact hsub)
    calc
      _ = ∫ y in d..e, d^(2*n)*ρ y := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ y in d..e, y^(2*n)*ρ y := by
        apply intervalIntegral.integral_mono_on hde.le
          ((hρ.const_mul _).intervalIntegrable_of_Icc hde.le) hi'
        intro y hy
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hy.1 _) (hn y (hsub hy))
      _ ≤ ∫ y in a..b, y^(2*n)*ρ y := by
        apply intervalIntegral.integral_mono_interval had.le hde.le heb.le
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact mul_nonneg (Even.pow_nonneg (even_two_mul n) y) (hn y ⟨hy.1.le, hy.2⟩)
        · exact hi
      _ ≤ _ := hm n
  have hineq (n : ℕ) : (∫ y in d..e, ρ y) ≤ C*((R/d)^2)^n := by
    have hd0 : 0 < d^(2*n) := pow_pos hd _
    have he : C*((R/d)^2)^n = (C*R^(2*n))/d^(2*n) := by
      rw [← pow_mul, div_pow]
      ring
    rw [he]
    exact (le_div_iff₀ hd0).mpr (by simpa [mul_comm] using hsmall n)
  have hratio0 : 0 ≤ (R/d)^2 := sq_nonneg _
  have hratio1 : (R/d)^2 < 1 := by
    have hp0 : 0 < R/d := div_pos hR hd
    have hp1 : R/d < 1 := (div_lt_one hd).mpr hRd
    nlinarith
  have hlim : Tendsto (fun n : ℕ => C*((R/d)^2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).const_mul C
  have hzero := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hineq)
  exact (not_le_of_gt hmpos) hzero

end CriticalFK.P76
