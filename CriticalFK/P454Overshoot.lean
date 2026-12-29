import CriticalFK.P454Step

/-! P454, step 7: the overshoot of the walk at exponential times: a linear identity for `F`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 P34

lemma lap_l {a : ℝ} (ha : 0 ≤ a) {m : Measure ℝ} [IsFiniteMeasure m] (h : ∀ᵐ x ∂m, 0 ≤ x) :
    ENNReal.ofReal (lap a m) = ∫⁻ x, ENNReal.ofReal (Real.exp (-a * x)) ∂m :=
  ofReal_integral_eq_lintegral_ofReal (expInt_bdd ha h) (ae_of_all _ fun x => (Real.exp_pos _).le)

lemma conv_neg_lint {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.map (fun x => -x) = μ) (P : Measure ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂(P ∗ μ) = ∫⁻ m, ∫⁻ y, f (m - y) ∂μ ∂P := by
  rw [Measure.lintegral_conv hf]
  refine lintegral_congr fun m => ?_
  conv_lhs => rw [← hs]
  rw [lintegral_map (f := fun y => f (m + y)) (hf.comp (measurable_const_add m)) measurable_neg]
  simp only [sub_eq_add_neg]

lemma inner {l a m : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (hm : 0 ≤ m) :
    ∫⁻ y, (Iio (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (a * x))) (m - y) ∂mix (expLaw l) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (R l x / (x + a)) * ENNReal.ofReal (Real.exp (-x * m)) := by
  have hi : Measurable ((Iio (0 : ℝ)).indicator fun x => ENNReal.ofReal (Real.exp (a * x))) :=
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))).indicator measurableSet_Iio
  have hg : Measurable fun y : ℝ => (Iio (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (a * x))) (m - y) :=
    hi.comp (by fun_prop)
  rw [step_lint hl hg fun y hy => indicator_of_notMem (by simp; linarith) _]
  have h1 : ∀ y : ℝ, (Iio (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (a * x))) (m - y) *
      ∫⁻ x in Ioi 0, ENNReal.ofReal (R l x) * ENNReal.ofReal (Real.exp (-(x * y))) =
      ∫⁻ x in Ioi 0, (Iio (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (a * x))) (m - y) *
        (ENNReal.ofReal (R l x) * ENNReal.ofReal (Real.exp (-(x * y)))) := fun y =>
    (lintegral_const_mul _ (((R_meas l).ennreal_ofReal).mul (by fun_prop))).symm
  simp only [h1]
  rw [lintegral_lintegral_swap (((hg.comp measurable_fst).mul (((R_meas l).ennreal_ofReal.comp measurable_snd).mul
    (by fun_prop))).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have h2 : ∀ y : ℝ, (Iio (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (a * x))) (m - y) *
      (ENNReal.ofReal (R l x) * ENNReal.ofReal (Real.exp (-(x * y)))) =
      (Ioi m).indicator (fun y => ENNReal.ofReal (R l x) * ENNReal.ofReal (Real.exp (a * (m - y) - x * y))) y := by
    intro y
    by_cases hy : m < y
    · rw [indicator_of_mem (show m - y ∈ Iio 0 by simpa using hy), indicator_of_mem (show y ∈ Ioi m from hy),
        mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
    · rw [indicator_of_notMem (show m - y ∉ Iio 0 by simpa using hy), indicator_of_notMem (show y ∉ Ioi m from hy),
        zero_mul]
  simp only [h2]
  rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hm), ltrans m,
    lintegral_const_mul _ (by fun_prop)]
  have h3 : ∀ v : ℝ, ENNReal.ofReal (Real.exp (a * (m - (m + v)) - x * (m + v))) =
      ENNReal.ofReal (Real.exp (-x * m)) * ENNReal.ofReal (Real.exp (-((x + a) * v))) := by
    intro v
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [h3]
  rw [lintegral_const_mul _ (by fun_prop), lexp (by linarith : 0 < x + a), div_eq_mul_inv,
    ENNReal.ofReal_mul (R_nonneg hl hx.le)]
  ring

lemma over_lint {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (n : ℕ) :
    ENNReal.ofReal (lap a (ovr (mix (expLaw l)) (n + 1))) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (R l x / (x + a)) *
        ENNReal.ofReal (lap x (killed (mix (expLaw l)) (Ici 0) n)) := by
  have := expLaw_prob hl
  set μ := mix (expLaw l)
  have hs : μ.map (fun x => -x) = μ := mix_neg (expLaw_pos l)
  rw [lap_l ha ((over_pos μ _).mono fun _ h => le_of_lt h), ovr, lintegral_map (by fun_prop) (by fun_prop), exitLaw,
    show ((Ici (0 : ℝ))ᶜ) = Iio 0 from compl_Ici, ← lintegral_indicator measurableSet_Iio]
  have e : ∀ x : ℝ, (Iio (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-a * -y))) x =
      (Iio (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (a * x))) x := by
    intro x; simp only [neg_mul_neg]
  simp only [e]
  rw [conv_neg_lint hs _ ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))).indicator
    measurableSet_Iio), lintegral_congr_ae ((killed_nonneg μ n).mono fun m hm => inner hl ha hm)]
  rw [lintegral_lintegral_swap ((((R_meas l).comp measurable_snd).div (by fun_prop)).ennreal_ofReal.mul
    (by fun_prop)).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [lintegral_const_mul _ (by fun_prop), lap_l (le_of_lt hx) (killed_nonneg μ n)]

lemma pgen_exp {l b x : ℝ} (hl : 0 < l) (hb : 0 < b) (hbl : b < l) (hx : 0 ≤ x) :
    pgen (expLaw l) x (1 - b / l) = F x l / F x b := by
  have := expLaw_prob hl
  have h1 : b / l < 1 := (div_lt_one hl).2 hbl
  have h2 : 0 < b / l := div_pos hb hl
  rw [pgen_eq (expLaw_pos l) hx (by linarith) (by linarith), F, F, ← Real.exp_sub,
    ← integral_sub (ell_int hx hl.le (by linarith)) (ell_int hx hb.le (by linarith))]
  congr 1
  refine integral_congr_ae (W_pos.mono fun u hu => ?_)
  have h3 : 0 ≤ x * u := mul_nonneg hx hu.le
  dsimp only
  rw [expLaw_gen hl h3, ← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
  congr 1
  have : 1 - (1 - b / l) * (l / (l + x * u)) = (b + x * u) / (l + x * u) := by field_simp; ring
  rw [this, inv_div]

/-- **The identity at finite rate.** -/
theorem rate_identity {l b a : ℝ} (hl : 0 < l) (hb : 0 < b) (hbl : b < l) (ha : 0 ≤ a) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - b / l) * (R l x / (x + a)) * (F x l / F x b)) =
      ENNReal.ofReal (1 - F a b / F a l) := by
  have := expLaw_prob hl
  set μ := mix (expLaw l) with hμ
  set z := 1 - b / l with hz
  have h1 : b / l < 1 := (div_lt_one hl).2 hbl
  have h2 : 0 < b / l := div_pos hb hl
  have z0 : 0 < z := by linarith
  have z1 : |z| < 1 := by rw [abs_of_pos z0]; linarith
  have hr := renewal_lap (μ := μ) (mix_neg (expLaw_pos l)) (killed_atom (expLaw_pos l)) ha z1
  have hp : ∑' n, lap a (killed μ (Ici 0) n) * z ^ n = F a l / F a b := pgen_exp hl hb hbl ha
  rw [hp] at hr
  have hN := summable_bdd _ (abs_lapN (μ := μ) ha) z1
  have hT : ∑' n, lap a (ovr μ n) * z ^ n = 1 - F a b / F a l := by
    have h3 := F_pos a l
    have h4 := F_pos a b
    generalize (∑' n, lap a (ovr μ n) * z ^ n) = T at hr
    field_simp at hr ⊢
    linarith
  rw [← hT, hN.of_norm.tsum_eq_zero_add]
  have n0 : lap a (ovr μ 0) = 0 := by simp [lap, ovr, exitLaw]
  have nn (n : ℕ) : 0 ≤ lap a (ovr μ n) :=
    (lap_mem ha (over_mass n) ((over_pos μ n).mono fun _ h => le_of_lt h)).1
  rw [n0, zero_mul, zero_add, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (nn _) (by positivity))
    ((summable_nat_add_iff 1).2 hN.of_norm)]
  have hlm (n : ℕ) : Measurable fun x => lap x (killed μ (Ici 0) n) := by
    unfold lap
    have : StronglyMeasurable (Function.uncurry fun (s x : ℝ) => Real.exp (-s * x)) :=
      (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
    exact this.integral_prod_right.measurable
  have mR : Measurable fun x => ENNReal.ofReal (R l x / (x + a)) :=
    ((R_meas l).div (measurable_id.add_const a)).ennreal_ofReal
  have mf (n : ℕ) : Measurable fun x => ENNReal.ofReal (R l x / (x + a)) * ENNReal.ofReal (lap x (killed μ (Ici 0) n)) :=
    mR.mul (hlm n).ennreal_ofReal
  have e1 (n : ℕ) : ENNReal.ofReal (lap a (ovr μ (n + 1)) * z ^ (n + 1)) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (R l x / (x + a)) * ENNReal.ofReal (lap x (killed μ (Ici 0) n)) *
        ENNReal.ofReal (z ^ (n + 1)) := by
    rw [ENNReal.ofReal_mul (nn _), over_lint hl ha, lintegral_mul_const _ (mf n)]
  simp only [e1]
  rw [← lintegral_tsum fun n => ((mf n).mul_const _).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have nP (n : ℕ) : 0 ≤ lap x (killed μ (Ici 0) n) := (lap_mem hx.le (killed_mass n) (killed_nonneg μ n)).1
  have hP := summable_bdd _ (abs_lapP (μ := μ) hx.le) z1
  have hR : 0 ≤ R l x / (x + a) := div_nonneg (R_nonneg hl hx.le) (by linarith)
  rw [← pgen_exp hl hb hbl hx.le, pgen, mul_comm z, mul_assoc, ENNReal.ofReal_mul hR, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg z0.le (mul_nonneg (nP n) (by positivity)))
      (hP.of_norm.mul_left z), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (nP n)]
  congr 2; ring

end CriticalFK.P454
