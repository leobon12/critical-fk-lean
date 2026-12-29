import CriticalFK.S20StatementsEntropy

/-! P395: `U10_4_binary` (p.189). The tangent inequality
`klFun x ≥ x log a - a + 1` with `a = 1/(2 P(A))` on `A` and `a = 1/2` off `A`. -/

noncomputable section
open MeasureTheory Set Filter InformationTheory
open scoped ENNReal Topology
namespace CriticalFK.P395

theorem klFun_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * Real.log a - a + 1 ≤ klFun x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [klFun]; exact ha.le
  · have h := Real.add_one_le_exp (Real.log (a / x))
    rw [Real.exp_log (by positivity), Real.log_div ha.ne' hx.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_div_cancel₀ _ hx.ne'] at h2
    unfold klFun
    nlinarith

theorem binary_bound {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A : Set X} {C : ℝ}
    (hA : MeasurableSet A) (hC : 0 ≤ C) (h : klDiv Q P ≤ ENNReal.ofReal C) (hp : 0 < P A) :
    (Q A).toReal * Real.log (1 / (P A).toReal) ≤ C + Real.log 2 := by
  have hne : klDiv Q P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hne
  have hkl : ∫ x, klFun (Q.rnDeriv P x).toReal ∂P ≤ C := by
    rw [← toReal_klDiv_eq_integral_klFun hac]
    exact ENNReal.toReal_le_of_le_ofReal hC h
  have hki : Integrable (fun x => klFun (Q.rnDeriv P x).toReal) P :=
    (integrable_klFun_rnDeriv_iff hac).2 hint
  have hri : Integrable (fun x => (Q.rnDeriv P x).toReal) P := Measure.integrable_toReal_rnDeriv
  have hrA : ∀ B, ∫ x in B, (Q.rnDeriv P x).toReal ∂P = Q.real B :=
    fun B => Measure.setIntegral_toReal_rnDeriv hac B
  have hp' : 0 < P.real A := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have key : ∀ (B : Set X) (a : ℝ), 0 < a →
      Q.real B * Real.log a - a * P.real B + P.real B ≤
        ∫ x in B, klFun (Q.rnDeriv P x).toReal ∂P := by
    intro B a ha
    have h1 : ∫ x in B, ((Q.rnDeriv P x).toReal * Real.log a - a + 1) ∂P =
        Q.real B * Real.log a - a * P.real B + P.real B := by
      have e1 : Integrable (fun x => (Q.rnDeriv P x).toReal * Real.log a) (P.restrict B) :=
        hri.integrableOn.mul_const _
      have e2 : Integrable (fun x => (Q.rnDeriv P x).toReal * Real.log a - a) (P.restrict B) :=
        e1.sub (integrable_const _)
      rw [integral_add e2 (integrable_const _), integral_sub e1 (integrable_const _),
        integral_mul_const, hrA]
      simp [mul_comm]
    rw [← h1]
    exact integral_mono (((hri.integrableOn.mul_const _).sub (integrable_const _)).add
      (integrable_const _)) hki.integrableOn
      fun x => klFun_tangent ENNReal.toReal_nonneg ha
  have h1 := key A (1 / P.real A * (1 / 2)) (by positivity)
  have h2 := key Aᶜ (1 / 2) (by norm_num)
  have h3 := integral_add_compl hA hki
  rw [Real.log_mul (by positivity) (by norm_num)] at h1
  have h4 : 1 / P.real A * (1 / 2) * P.real A = 1 / 2 := by field_simp
  have h5 : Real.log (1 / 2) = - Real.log 2 := by simp
  rw [h4, h5] at h1
  rw [h5, probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h2
  change Q.real A * Real.log (1 / P.real A) ≤ C + Real.log 2
  nlinarith

theorem U10_4_binary_of : CriticalFK.S20.U10_4_binary := by
  refine ⟨?_, ?_⟩
  · intro X _ Q P _ _ A C hA hC h
    refine ⟨fun h0 => ?_, fun hp _ => binary_bound Q P hA hC h hp⟩
    exact (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).1 h0
  · rintro X _ Q P hQ hP ⟨C, hC, hKL⟩ A hA hlim
    have hKL' : ∀ n, klDiv (Q n) (P n) ≤ ENNReal.ofReal C.toReal := fun n => by
      rw [ENNReal.ofReal_toReal hC.ne]; exact hKL n
    rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top] at hlim ⊢
    rw [ENNReal.toReal_zero] at hlim ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (g := fun n => (C.toReal + Real.log 2) /
        Real.log (1 / max (P n (A n)).toReal (1 / (n + 2 : ℝ)))) ?_ ?_
    · have hlt : ∀ᶠ n in atTop, (P n (A n)).toReal < 1 := hlim.eventually_lt_const one_pos
      filter_upwards [hlt] with n hn
      have hn2 : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hm0 : 0 < max (P n (A n)).toReal (1 / (n + 2 : ℝ)) := lt_max_of_lt_right (by positivity)
      have hlog : 0 < Real.log (1 / max (P n (A n)).toReal (1 / (n + 2 : ℝ))) :=
        Real.log_pos (by rw [lt_div_iff₀ hm0, one_mul]; exact max_lt hn hn2)
      rw [le_div_iff₀ hlog]
      rcases eq_or_ne (P n (A n)) 0 with h0 | h0
      · have : Q n (A n) = 0 :=
          (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKL' n))).1 h0
        rw [this, ENNReal.toReal_zero, zero_mul]
        exact add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two)
      · have hp : 0 < (P n (A n)).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
        refine le_trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
          (binary_bound (Q n) (P n) (hA n) ENNReal.toReal_nonneg (hKL' n) (pos_iff_ne_zero.2 h0))
        exact Real.log_le_log (by positivity)
          (one_div_le_one_div_of_le hp (le_max_left _ _))
    · refine Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_log_atTop.comp ?_)
      simp only [one_div]
      refine Tendsto.inv_tendsto_nhdsGT_zero (𝕜 := ℝ)
        (f := fun n : ℕ => max (P n (A n)).toReal ((n + 2 : ℝ))⁻¹)
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Tendsto (fun n : ℕ => ((n + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        simpa using hlim.max h2
      · refine Eventually.of_forall fun n => ?_
        have h3 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        exact lt_max_of_lt_right h3

end CriticalFK.P395
