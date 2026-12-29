import CriticalFK.P454Path

/-! P454, step 17: the limit of the grid identity. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MoT
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 S42

/-- Test functions of the time, through `y = e^{-s}`; zero for `s ≤ 0`. -/
def gg (j : ℕ) (y : ℝ) : ℝ := max 0 (1 - y) * y ^ j

lemma gg_cont (j : ℕ) : Continuous (gg j) := by unfold gg; fun_prop
lemma gg_nn (j : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gg j y := mul_nonneg (le_max_left _ _) (pow_nonneg hy _)
lemma gg_zero (j : ℕ) {y : ℝ} (hy : 1 ≤ y) : gg j y = 0 := by unfold gg; rw [max_eq_left (by linarith), zero_mul]
lemma gg_le (j : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : gg j y ≤ 1 := by
  unfold gg; rw [max_eq_right (by linarith)]
  exact (mul_le_mul (by linarith : 1 - y ≤ 1) (pow_le_one₀ hy hy1) (pow_nonneg hy _) zero_le_one).trans_eq (one_mul 1)

variable {μ : Measure SidePath} {M : Measure (ℝ × ℝ)} [IsProbabilityMeasure M]

lemma vv_le (hμ : IsCauchySide μ) {P P' : SidePath → ℝ → Prop} (hP : Good P μ) (hP' : Good P' μ) (h : ∀ w z, P w z → P' w z)
    (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : vv P μ t c y ≤ vv P' μ t c y := by
  have := hμ.prob
  refine integral_mono_ae (vint_int hP t hc y) (vint_int hP' t hc y) (ae_of_all _ fun w => ?_)
  unfold vint
  by_cases h1 : P w (y - w.val t)
  · rw [ite_eq_left h1, ite_eq_left (h _ _ h1)]
  · rw [ite_eq_right h1]; split_ifs
    · positivity
    · exact le_rfl

lemma vv_tendsto (hμ : IsCauchySide μ) (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    Tendsto (fun r => vv (ok t r) μ t c y) atTop (𝓝 (vv (okAll t) μ t c y)) := by
  have := hμ.prob
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun r => (vint_int (ok_good hμ t r) t hc y).aestronglyMeasurable) (integrable_const _)
    (fun r => (vint_bd (ok_good hμ t r) t hc).mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw y).1]; exact (hw y).2) (ae_of_all _ fun w => ?_)
  by_cases h : okAll t w (y - w.val t)
  · refine tendsto_const_nhds.congr fun r => ?_
    unfold vint; rw [ite_eq_left h, ite_eq_left (h r)]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun r hr => ?_)
    unfold vint; beta_reduce; rw [ite_eq_right h, ite_eq_right fun h' => hk (ok_anti hr h')]

lemma vv_meas (hμ : IsCauchySide μ) {P : SidePath → ℝ → Prop} (hP : Good P μ) (t : ℝ≥0) (c : ℝ) : Measurable (vv P μ t c) := by
  have := hμ.prob
  have : StronglyMeasurable (Function.uncurry fun (y : ℝ) (w : SidePath) => vint P t c y w) :=
    (vint_meas hP t c).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- Integrability of the products which occur. -/
lemma vg_int (hμ : IsCauchySide μ) {P : SidePath → ℝ → Prop} (hP : Good P μ) (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (j : ℕ)
    {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] (hρ : OnQ ρ) :
    Integrable (fun p : ℝ × ℝ => vv P μ t c p.1 * gg j (Real.exp (-p.2))) ρ := by
  have := hμ.prob
  refine Integrable.of_bound (C := 1) (((vv_meas hμ hP t c).comp measurable_fst).mul
    ((gg_cont j).measurable.comp (by fun_prop))).aestronglyMeasurable (hρ.mono fun p hp => ?_)
  have h1 := vv_mem hP t hc p.1
  have h2 := gg_nn j (Real.exp_pos (-p.2)).le
  have h3 := gg_le j (Real.exp_pos (-p.2)).le (Real.exp_le_one_iff.2 (by linarith [hp.2]))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2)]
  exact (mul_le_mul h1.2 h3 h2 zero_le_one).trans_eq (one_mul 1)

/-- The grid identity with real integrals. -/
lemma grid_real (hμ : IsCauchySide μ) {t : ℝ≥0} (ht : 0 < t) (k i j : ℕ) :
    ∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂Qd ((t / 2 ^ k : ℝ≥0) : ℝ) =
      Real.exp (-t) * ∫ p, vv (ok t k) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂Qd ((t / 2 ^ k : ℝ≥0) : ℝ) := by
  have := hμ.prob
  have hc : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) < ((t / 2 ^ k : ℝ≥0) : ℝ) := by have : 0 < t / 2 ^ k := by positivity
                                                    exact_mod_cast this
  have hg : Measurable fun s : ℝ => ENNReal.ofReal (gg j (Real.exp (-s))) :=
    ((gg_cont j).measurable.comp (by fun_prop)).ennreal_ofReal
  have h := grid_identity (d := ((t / 2 ^ k : ℝ≥0) : ℝ)) (t := t) (2 ^ k) hd (by exact_mod_cast dy t k)
    (φ := fun x => ENNReal.ofReal (Real.exp (-(((i : ℝ) + 1) * x)))) (by fun_prop) hg
    (fun s hs => by rw [gg_zero j (Real.one_le_exp (by linarith))]; simp)
  simp only [trans_eq hμ t k hc] at h
  have e1 : ∀ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(((i : ℝ) + 1) * p.1))) * ENNReal.ofReal (gg j (Real.exp (-(p.2 - t)))) =
      ENNReal.ofReal (Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2))) := by
    intro p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 3
    · congr 1; push_cast; ring
    · congr 1; ring
  have e2 : ∀ p : ℝ × ℝ, ENNReal.ofReal (vv (ok t k) μ t ((i : ℝ) + 1) p.1) * ENNReal.ofReal (gg j (Real.exp (-p.2))) =
      ENNReal.ofReal (vv (ok t k) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2))) := fun p =>
    (ENNReal.ofReal_mul (vv_mem (ok_good hμ t k) t hc _).1).symm
  simp only [e1, e2] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => mul_nonneg (by positivity) (gg_nn j (by positivity)))
      (Measurable.mul (by fun_prop) ((gg_cont j).measurable.comp (by fun_prop))).aestronglyMeasurable, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p => mul_nonneg (vv_mem (ok_good hμ t k) t hc _).1 (gg_nn j (by positivity)))
      (((vv_meas hμ (ok_good hμ t k) t _).comp measurable_fst).mul ((gg_cont j).measurable.comp (by fun_prop))).aestronglyMeasurable]

/-- **The identity in the limit.** -/
theorem limit_identity (hμ : IsCauchySide μ) (hQ : OnQ M) (hL : ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹)
    (hac : M ≪ volume) {t : ℝ≥0} (ht : 0 < t) (i j : ℕ) :
    ∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂M =
      Real.exp (-t) * ∫ p, vv (okAll t) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂M := by
  have := hμ.prob
  have hc : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (t : ℝ)
  have hK2 : (t : ℝ) ≤ 2 ^ K := hK.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le)
  let d : ℕ → ℝ := fun k => ((t / 2 ^ (k + K) : ℝ≥0) : ℝ)
  have hde (k : ℕ) : d k = t / 2 ^ K * (1 / 2) ^ k := by simp only [d]; push_cast; rw [pow_add, one_div, inv_pow]; field_simp
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hd (k : ℕ) : 0 < d k := by rw [hde]; positivity
  have hd1 (k : ℕ) : d k ≤ 1 := by
    rw [hde]
    exact (mul_le_mul ((div_le_one (by positivity)).2 hK2) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      zero_le_one).trans_eq (one_mul 1)
  have hl : Tendsto d atTop (𝓝 0) := by
    simp only [funext hde]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul ((t : ℝ) / 2 ^ K)
  have fin (k : ℕ) := Qd_fin (hd k)
  have oq (k : ℕ) := Qd_onQ (hd k)
  have hm (i j : ℕ) : Tendsto (fun k => lap2 (Qd (d k)) i j) atTop (𝓝 (lap2 M i j)) := by
    rw [hL _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact Qd_lim (Nat.cast_nonneg _) (Nat.cast_nonneg _) d hd hd1 hl
  have hA : Tendsto (fun k => ∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂Qd (d k)) atTop
      (𝓝 (∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂M)) := by
    have hg : Continuous fun y => gg j (Real.exp t * y) := (gg_cont j).comp (by fun_prop)
    exact q_conv oq hQ hm (f := fun y => y ^ (i + 1)) (by fun_prop) hg.continuousOn (by fun_prop) hg.measurable
  have hX : Tendsto (fun k => ∫ p, vv (ok t (k + K)) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂Qd (d k)) atTop
      (𝓝 (Real.exp t * ∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂M)) := by
    refine (hA.const_mul (Real.exp t)).congr fun k => ?_
    rw [grid_real hμ ht (k + K) i j, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hP {P : SidePath → ℝ → Prop} (hP : Good P μ) :
      Tendsto (fun k => ∫ p, vv P μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂Qd (d k)) atTop
        (𝓝 (∫ p, vv P μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂M)) := by
    have e (y : ℝ) : Real.exp (-(((i : ℝ) + 1) * y)) * (Real.exp (((i : ℝ) + 1) * y) * vv P μ t ((i : ℝ) + 1) y) =
        vv P μ t ((i : ℝ) + 1) y := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have := squeeze (vv_mono hP t hc.le) oq hQ hac hm hc.le
      (fun y => mul_nonneg (Real.exp_pos _).le (vv_mem hP t hc.le y).1)
      (fun y => by rw [e]; exact (vv_mem hP t hc.le y).2) (by simp only [e]; exact vv_lim hP t hc)
      (gg_cont j).continuousOn (gg_cont j).measurable fun x hx => gg_nn j hx.1
    simpa only [e] using this
  have cmp {P P' : SidePath → ℝ → Prop} (hP : Good P μ) (hP' : Good P' μ) (h : ∀ w z, P w z → P' w z) (k : ℕ) :
      ∫ p, vv P μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂Qd (d k) ≤
        ∫ p, vv P' μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂Qd (d k) :=
    integral_mono (vg_int hμ hP t hc.le j (oq k)) (vg_int hμ hP' t hc.le j (oq k)) fun p =>
      mul_le_mul_of_nonneg_right (vv_le hμ hP hP' h t hc.le _) (gg_nn j (Real.exp_pos _).le)
  have low := le_of_tendsto_of_tendsto' (hP (okAll_good hμ t)) hX fun k =>
    cmp (okAll_good hμ t) (ok_good hμ t (k + K)) (fun w z h => h _) k
  have up (r : ℕ) := le_of_tendsto_of_tendsto hX (hP (ok_good hμ t r)) ((eventually_ge_atTop r).mono fun k hk =>
    cmp (ok_good hμ t (k + K)) (ok_good hμ t r) (fun w z h => ok_anti (by omega) h) k)
  have lim : Tendsto (fun r => ∫ p, vv (ok t r) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂M) atTop
      (𝓝 (∫ p, vv (okAll t) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2)) ∂M)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun r => (vg_int hμ (ok_good hμ t r) t hc.le j hQ).aestronglyMeasurable) (integrable_const _)
      (fun r => hQ.mono fun p hp => ?_) (ae_of_all _ fun p => (vv_tendsto hμ t hc.le p.1).mul_const _)
    have h1 := vv_mem (ok_good hμ t r) t hc.le p.1
    have h2 := gg_nn j (Real.exp_pos (-p.2)).le
    have h3 := gg_le j (Real.exp_pos (-p.2)).le (Real.exp_le_one_iff.2 (by linarith [hp.2]))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2)]
    exact (mul_le_mul h1.2 h3 h2 zero_le_one).trans_eq (one_mul 1)
  have eq := le_antisymm (ge_of_tendsto' lim up) low
  rw [← eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end CriticalFK.P454
