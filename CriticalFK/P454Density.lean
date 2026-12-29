import CriticalFK.P454Grid
import CriticalFK.P454Step

/-! P454, step 10: the limit measure has a density: `b M = M * (b/(π(a²+b²)))` by the derivative of the Laplace transform. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454

/-- The Cauchy kernel with the weight `e^{-b}`. -/
def V : Measure (ℝ × ℝ) := ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))).withDensity fun p =>
  ENNReal.ofReal (p.2 * Real.exp (-p.2) / (Real.pi * (p.1 ^ 2 + p.2 ^ 2)))

lemma V_ac : V ≪ volume := by
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [Measure.prod_restrict]; exact Measure.restrict_le_self.absolutelyContinuous

lemma V_onQ : OnQ V := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩

lemma V_lap_l {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (-(a * p.1 + b * p.2))) ∂V = ∫⁻ u, ENNReal.ofReal (1 + b + a * u)⁻¹ ∂W := by
  have mk : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * Real.exp (-p.2) / (Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by
    fun_prop
  have me : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(a * p.1 + b * p.2))) := by fun_prop
  rw [V, lintegral_withDensity_eq_lintegral_mul _ mk me, lintegral_prod_symm _ (mk.mul me).aemeasurable, W_lint (by fun_prop)]
  have h1 : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioi 0, ((fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * Real.exp (-p.2) /
      (Real.pi * (p.1 ^ 2 + p.2 ^ 2)))) * fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(a * p.1 + b * p.2)))) (x, y) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (wd u) * ENNReal.ofReal (Real.exp (-((1 + b + a * u) * y))) := by
    intro y hy
    have hy : 0 < y := hy
    rw [lscale hy]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul (wd_pos u).le]
    congr 1
    have : Real.exp (-((1 + b + a * u) * y)) = Real.exp (-y) * Real.exp (-(a * (y * u) + b * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; unfold wd; field_simp; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap (by unfold wd; fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : 0 < u := hu
  rw [lintegral_const_mul _ (by fun_prop), lexp (by positivity)]

lemma inv_int {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Integrable (fun u => (1 + b + a * u)⁻¹) W := by
  refine Integrable.of_bound (C := 1) (by fun_prop : Measurable _).aestronglyMeasurable (W_pos.mono fun u hu => ?_)
  have : 1 ≤ 1 + b + a * u := by have := mul_nonneg ha hu.le; linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ this

lemma inv_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ᵐ[W] fun u => (1 + b + a * u)⁻¹ :=
  W_pos.mono fun u hu => by dsimp only [Pi.zero_apply]; positivity

lemma V_lap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lap2 V a b = ∫ u, (1 + b + a * u)⁻¹ ∂W := by
  rw [lap2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop), V_lap_l ha hb,
    integral_eq_lintegral_of_nonneg_ae (inv_nn ha hb) (inv_int ha hb).aestronglyMeasurable]

instance : IsFiniteMeasure V := by
  have := V_lap_l le_rfl le_rfl
  simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul, inv_one] at this
  exact ⟨by rw [this]; exact measure_lt_top _ _⟩

lemma lap2_conv (M N : Measure (ℝ × ℝ)) [IsFiniteMeasure M] [IsFiniteMeasure N] (a b : ℝ) :
    lap2 (M ∗ N) a b = lap2 M a b * lap2 N a b := by
  rw [lap2, Measure.conv, integral_map (by fun_prop) (by fun_prop), lap2, lap2, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Prod.fst_add, Prod.snd_add, ← Real.exp_add]; congr 1; ring

lemma mul_exp_le {c y : ℝ} (hc : 0 < c) : y * Real.exp (-(c * y)) ≤ c⁻¹ := by
  have h1 := Real.add_one_le_exp (c * y)
  have h2 := Real.exp_pos (c * y)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h2, inv_mul_eq_div, le_div_iff₀ hc]
  nlinarith

variable {M : Measure (ℝ × ℝ)} [IsProbabilityMeasure M]

lemma deriv_M (hQ : OnQ M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasDerivAt (fun b => lap2 M a b) (∫ p, -p.2 * Real.exp (-(a * p.1 + b * p.2)) ∂M) b := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (b / 2))
    (F := fun b (p : ℝ × ℝ) => Real.exp (-(a * p.1 + b * p.2)))
    (F' := fun b (p : ℝ × ℝ) => -p.2 * Real.exp (-(a * p.1 + b * p.2))) (bound := fun _ => (b / 2)⁻¹)
    (Ioi_mem_nhds (by linarith)) (.of_forall fun x => by fun_prop) (lap2_int hQ ha hb.le) (by fun_prop) ?_
    (integrable_const _) (ae_of_all _ fun p x _ => ?_)).2
  · filter_upwards [hQ] with p hp x hx
    have hx : b / 2 < x := hx
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hp.2, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hp.2) (mul_exp_le (c := b / 2) (by linarith))
    have h1 := mul_nonneg ha hp.1
    have h2 := mul_le_mul_of_nonneg_right hx.le hp.2
    linarith
  · have h1 : HasDerivAt (fun x : ℝ => -(a * p.1 + x * p.2)) (-p.2) x := by
      exact ((((hasDerivAt_id x).mul_const p.2).const_add (a * p.1)).neg).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)

lemma deriv_F {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasDerivAt (fun b => (F a (1 + b))⁻¹) (-((F a (1 + b))⁻¹ * ∫ u, (1 + b + a * u)⁻¹ ∂W)) b := by
  have h : HasDerivAt (fun b => ∫ u, Real.log (1 + b + a * u) ∂W) (∫ u, (1 + b + a * u)⁻¹ ∂W) b := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (0 : ℝ))
      (F := fun b (u : ℝ) => Real.log (1 + b + a * u)) (F' := fun b (u : ℝ) => (1 + b + a * u)⁻¹) (bound := fun _ => 1)
      (Ioi_mem_nhds hb) (.of_forall fun x => log_meas _ _) (ell_int ha (by linarith) (by linarith))
      (inv_int ha hb.le).aestronglyMeasurable ?_ (integrable_const _) ?_).2
    · filter_upwards [W_pos] with u hu x hx
      have hx : 0 < x := hx
      have : 1 ≤ 1 + x + a * u := by have := mul_nonneg ha hu.le; linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ this
    · filter_upwards [W_pos] with u hu x hx
      have hx : 0 < x := hx
      have h0 : 0 < 1 + x + a * u := by have := mul_nonneg ha hu.le; linarith
      have h1 : HasDerivAt (fun x : ℝ => 1 + x + a * u) 1 x := ((hasDerivAt_id x).const_add 1).add_const _
      simpa using h1.log h0.ne'
  have e : (fun b => (F a (1 + b))⁻¹) = fun b => Real.exp (-∫ u, Real.log (1 + b + a * u) ∂W) := by
    funext b; rw [F, Real.exp_neg]
  rw [e]
  refine h.neg.exp.congr_deriv ?_
  rw [F, ← Real.exp_neg]; simp only [Pi.neg_apply]; ring_nf

/-- **Absolute continuity.** -/
theorem M_ac (hQ : OnQ M) (hL : ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹) : M ≪ volume := by
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
      ∫ p, p.2 * Real.exp (-(a * p.1 + b * p.2)) ∂M = lap2 (M ∗ V) a b := by
    have h1 := (deriv_M hQ ha hb).congr_of_eventuallyEq (f₁ := fun b => (F a (1 + b))⁻¹)
      (Filter.eventually_of_mem (Ioi_mem_nhds hb) fun x hx => (hL a x ha (le_of_lt hx)).symm)
    have h2 := h1.unique (deriv_F ha hb)
    rw [lap2_conv, hL a b ha hb.le, V_lap ha hb.le]
    simp only [neg_mul, integral_neg] at h2
    linarith
  have m1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * Real.exp (-p.2)) := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-p.2)) := by fun_prop
  let N1 := M.withDensity fun p => ENNReal.ofReal (p.2 * Real.exp (-p.2))
  let N2 := (M ∗ V).withDensity fun p => ENNReal.ofReal (Real.exp (-p.2))
  have hMV : OnQ (M ∗ V) := by
    unfold OnQ Measure.conv
    rw [ae_map_iff (by fun_prop) mQ]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ, Measure.quasiMeasurePreserving_snd.ae V_onQ] with z h1 h2
    exact ⟨add_nonneg h1.1 h2.1, add_nonneg h1.2 h2.2⟩
  have q1 : OnQ N1 := (withDensity_absolutelyContinuous _ _).ae_le hQ
  have q2 : OnQ N2 := (withDensity_absolutelyContinuous _ _).ae_le hMV
  have f1 : IsFiniteMeasure N1 := by
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun p => ?_) (by simp)))
    have := mul_exp_le (c := 1) (y := p.2) one_pos
    rw [one_mul, inv_one] at this
    exact ENNReal.ofReal_le_one.2 this
  have f2 : IsFiniteMeasure N2 := by
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1)
      (hMV.mono fun p hp => ?_)) (by simp)))
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [hp.2]))
  have hN : N1 = N2 := by
    refine q_uniq q1 q2 fun i j => ?_
    have hj : (0 : ℝ) < j + 1 := by positivity
    have e1 : lap2 N1 i j = ∫ p, p.2 * Real.exp (-(i * p.1 + ((j : ℝ) + 1) * p.2)) ∂M := by
      rw [lap2, integral_withDensity_eq_integral_toReal_smul m1 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (hQ.mono fun p hp => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg hp.2 (Real.exp_pos _).le), smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have e2 : lap2 N2 i j = lap2 (M ∗ V) i ((j : ℝ) + 1) := by
      rw [lap2, integral_withDensity_eq_integral_toReal_smul m2 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), lap2]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
      congr 1; ring
    rw [e1, e2, key (Nat.cast_nonneg i) hj]
  have ac1 : N1 ≪ volume := by
    rw [hN]
    exact (withDensity_absolutelyContinuous _ _).trans (Measure.conv_absolutelyContinuous V_ac)
  -- no mass on `b = 0`
  have h0 : ∀ᵐ p ∂M, 0 < p.2 := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    have h1 (j : ℕ) : M.real {p | p.2 = 0} ≤ (√(1 + (j : ℝ)))⁻¹ := by
      have h2 := hL 0 j le_rfl (Nat.cast_nonneg j)
      rw [F_zero_left (by positivity)] at h2
      rw [← h2, lap2, ← integral_indicator_one hs]
      refine integral_mono_ae ((integrable_const 1).indicator hs) (lap2_int hQ le_rfl (Nat.cast_nonneg j)) ?_
      refine ae_of_all _ fun p => ?_
      by_cases hp : p.2 = 0
      · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 = 0} from hp)]; simp [hp]
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 = 0} from hp)]; positivity
    have h3 : Tendsto (fun j : ℕ => (√(1 + (j : ℝ)))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
    have h4 : M.real {p | p.2 = 0} = 0 := le_antisymm (ge_of_tendsto' h3 h1) measureReal_nonneg
    have h5 : ∀ᵐ p ∂M, p.2 ≠ 0 := by
      rw [ae_iff]; simpa using (measureReal_eq_zero_iff).1 h4
    filter_upwards [hQ, h5] with p hp h using lt_of_le_of_ne hp.2 (Ne.symm h)
  refine Measure.AbsolutelyContinuous.mk fun s hs hv => ?_
  have h1 : N1 s = 0 := ac1 hv
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff m1] at h1
  have h2 := (ae_restrict_iff' hs).1 h1
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h2, h0] with p h3 h4 h5
  have := h3 h5
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (mul_pos h4 (Real.exp_pos _)))

end CriticalFK.P454
