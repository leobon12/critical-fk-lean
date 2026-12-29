import CriticalFK.P454Mix
import CriticalFK.P454Plane

/-! P454, step 9: the walk at the times `kδ`. The measures `√δ ∑_n e^{-nδ} P_n ⊗ δ_{nδ}` converge; their limit has the Laplace
transform `1 / F a (1+b)`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 P34

/-- The Cauchy step for the time `d`. -/
abbrev stepd (d : ℝ) : Measure ℝ := mix (Measure.dirac d)

lemma dirac_pos {d : ℝ} (hd : 0 < d) : ∀ᵐ x ∂Measure.dirac d, 0 < x := by
  rw [ae_dirac_iff measurableSet_Ioi]; exact hd

lemma stepd_eq (d : ℝ≥0) : stepd d = cauchyMeasure 0 d := by
  rw [stepd, mix, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop), cauchy_scale d]; rfl

/-- The walk at grid times, killed below zero. -/
abbrev Pd (d : ℝ) (n : ℕ) : Measure ℝ := killed (stepd d) (Ici 0) n

lemma pgen_grid {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 < b) :
    pgen (Measure.dirac d) a (Real.exp (-(b * d))) =
      Real.exp (∫ u, -Real.log (1 - Real.exp (-(d * (b + a * u)))) ∂W) := by
  rw [pgen_eq (dirac_pos hd) ha (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by nlinarith))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [gen, lap, integral_dirac, ← Real.exp_add]
  congr 4; ring

/-- Bounds for `(1-e^{-ds})/d`. -/
lemma quot_bound {d s : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hs : 0 < s) :
    |Real.log ((1 - Real.exp (-(d * s))) / d)| ≤ |Real.log s| + Real.log (1 + s) := by
  have hds : 0 < d * s := by positivity
  have h1 : 1 - Real.exp (-(d * s)) ≤ d * s := by have := Real.add_one_le_exp (-(d * s)); linarith
  have h2 : d * s / (1 + d * s) ≤ 1 - Real.exp (-(d * s)) := by
    have h3 := Real.add_one_le_exp (d * s)
    rw [Real.exp_neg]
    have h4 : (Real.exp (d * s))⁻¹ ≤ (1 + d * s)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h5 : d * s / (1 + d * s) = 1 - (1 + d * s)⁻¹ := by field_simp; ring
    linarith
  have h3 : (1 - Real.exp (-(d * s))) / d ≤ s := by rw [div_le_iff₀ hd]; linarith
  have h4 : s / (1 + s) ≤ (1 - Real.exp (-(d * s))) / d := by
    rw [le_div_iff₀ hd]
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, mul_comm s d]
    gcongr; nlinarith
  have h0 : 0 < s / (1 + s) := by positivity
  have h5 := Real.log_le_log (h0.trans_le h4) h3
  have h6 := Real.log_le_log h0 h4
  rw [Real.log_div hs.ne' (by positivity)] at h6
  have h7 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + s)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log s), le_abs_self (Real.log s)]

lemma quot_lim {s : ℝ} (d : ℕ → ℝ) (hd : ∀ k, 0 < d k) (hl : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k => (1 - Real.exp (-(d k * s))) / d k) atTop (𝓝 s) := by
  have h : HasDerivAt (fun x => 1 - Real.exp (-(x * s))) s 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const s).neg.exp).const_sub 1
    simpa using this
  have h2 := h.tendsto_slope_zero
  have h3 : Tendsto d atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall fun k => (hd k).ne'⟩
  refine (h2.comp h3).congr fun k => ?_
  simp only [Function.comp, zero_add, smul_eq_mul, zero_mul, neg_zero, Real.exp_zero, sub_self, sub_zero]
  rw [inv_mul_eq_div]

/-- **The limit of the generating functions.** -/
theorem grid_lim {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (d : ℕ → ℝ) (hd : ∀ k, 0 < d k) (hd1 : ∀ k, d k ≤ 1)
    (hl : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k => √(d k) * pgen (Measure.dirac (d k)) a (Real.exp (-(b * d k)))) atTop (𝓝 (F a b)⁻¹) := by
  have hs (u : ℝ) (hu : 0 < u) : 0 < b + a * u := by positivity
  have hq (k : ℕ) (u : ℝ) (hu : 0 < u) : 0 < 1 - Real.exp (-(d k * (b + a * u))) := by
    have := Real.exp_lt_one_iff.2 (by have := mul_pos (hd k) (hs u hu); linarith : -(d k * (b + a * u)) < 0); linarith
  have hbd : Integrable (fun u => |Real.log (b + a * u)| + Real.log ((1 + b) + a * u)) W :=
    (ell_int ha hb.le (by linarith)).abs.add (ell_int ha (by linarith) (by linarith))
  have mq (k : ℕ) : AEStronglyMeasurable (fun u => Real.log ((1 - Real.exp (-(d k * (b + a * u)))) / d k)) W :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  have bq (k : ℕ) : ∀ᵐ u ∂W, ‖Real.log ((1 - Real.exp (-(d k * (b + a * u)))) / d k)‖ ≤
      |Real.log (b + a * u)| + Real.log ((1 + b) + a * u) := by
    filter_upwards [W_pos] with u hu
    have := quot_bound (hd k) (hd1 k) (hs u hu)
    rw [Real.norm_eq_abs, add_assoc 1 b]; exact this
  have h1 : Tendsto (fun k => ∫ u, Real.log ((1 - Real.exp (-(d k * (b + a * u)))) / d k) ∂W) atTop
      (𝓝 (∫ u, Real.log (b + a * u) ∂W)) := by
    refine tendsto_integral_of_dominated_convergence _ mq hbd bq ?_
    filter_upwards [W_pos] with u hu
    exact (quot_lim d hd hl).log (hs u hu).ne'
  have h2 := (Real.continuous_exp.tendsto _).comp h1.neg
  rw [Real.exp_neg] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp]
  rw [pgen_grid (hd k) ha hb]
  have e : (fun u => -Real.log (1 - Real.exp (-(d k * (b + a * u))))) =ᵐ[W]
      fun u => -Real.log ((1 - Real.exp (-(d k * (b + a * u)))) / d k) - Real.log (d k) := by
    filter_upwards [W_pos] with u hu
    rw [Real.log_div (hq k u hu).ne' (hd k).ne']; ring
  rw [integral_congr_ae e, integral_sub (f := fun u => -Real.log ((1 - Real.exp (-(d k * (b + a * u)))) / d k))
    ((hbd.mono' (mq k) (bq k)).neg) (integrable_const _), integral_neg,
    integral_const, W_mass, Real.exp_sub]
  have : Real.exp ((1 / 2 : ℝ) • Real.log (d k)) = √(d k) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hd k), smul_eq_mul, mul_comm]
  rw [this]
  have := (Real.sqrt_pos.2 (hd k)).ne'
  field_simp

/-- `√d ∑ e^{-nd} P_n ⊗ δ_{nd}`. -/
def Qd (d : ℝ) : Measure (ℝ × ℝ) := Measure.sum fun n : ℕ =>
  ENNReal.ofReal (√d * Real.exp (-(n * d))) • (Pd d n).map fun x => (x, (n : ℝ) * d)

lemma Qd_lint (d : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂Qd d = ∑' n : ℕ, ENNReal.ofReal (√d * Real.exp (-(n * d))) * ∫⁻ x, f (x, n * d) ∂Pd d n := by
  rw [Qd, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, lintegral_map hf (by fun_prop), smul_eq_mul]

lemma mQ : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := measurableSet_Ici.prod measurableSet_Ici

lemma Qd_onQ {d : ℝ} (hd : 0 < d) : OnQ (Qd d) := by
  unfold OnQ Qd
  rw [Measure.ae_sum_iff' mQ]
  intro n
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (by fun_prop) mQ]
  exact (killed_nonneg _ n).mono fun x hx => ⟨hx, by positivity⟩

lemma Qd_lap_l {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (-(a * p.1 + b * p.2))) ∂Qd d =
      ENNReal.ofReal (√d * pgen (Measure.dirac d) a (Real.exp (-((1 + b) * d)))) := by
  have z1 : |Real.exp (-((1 + b) * d))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hP := (summable_bdd _ (abs_lapP (μ := stepd d) ha) z1).of_norm
  have nP (n : ℕ) : 0 ≤ lap a (Pd d n) := (lap_mem ha (killed_mass n) (killed_nonneg _ n)).1
  rw [Qd_lint d (by fun_prop), pgen, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (nP n) (by positivity))) (hP.mul_left _)]
  refine tsum_congr fun n => ?_
  have e : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x + b * (n * d)))) =
      ENNReal.ofReal (Real.exp (-(b * (n * d)))) * ENNReal.ofReal (Real.exp (-a * x)) := by
    intro x; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (expInt_bdd ha (killed_nonneg _ n))
    (ae_of_all _ fun x => (Real.exp_pos _).le), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change √d * Real.exp (-(n * d)) * (Real.exp (-(b * (n * d))) * lap a (Pd d n)) = _
  rw [← Real.exp_nat_mul]
  have : Real.exp (n * -((1 + b) * d)) = Real.exp (-(n * d)) * Real.exp (-(b * (n * d))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma pgen_nonneg {d a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 ≤ pgen (Measure.dirac d) a z :=
  tsum_nonneg fun n => mul_nonneg (lap_mem ha (killed_mass n) (killed_nonneg _ n)).1 (by positivity)

lemma Qd_fin {d : ℝ} (hd : 0 < d) : IsFiniteMeasure (Qd d) := by
  have := Qd_lap_l hd le_rfl le_rfl
  simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul] at this
  exact ⟨by rw [this]; exact ENNReal.ofReal_lt_top⟩

lemma Qd_lap {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lap2 (Qd d) a b = √d * pgen (Measure.dirac d) a (Real.exp (-((1 + b) * d))) := by
  rw [lap2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop),
    Qd_lap_l hd ha hb, ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (pgen_nonneg ha (Real.exp_pos _).le))]

theorem Qd_lim {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ → ℝ) (hd : ∀ k, 0 < d k) (hd1 : ∀ k, d k ≤ 1)
    (hl : Tendsto d atTop (𝓝 0)) : Tendsto (fun k => lap2 (Qd (d k)) a b) atTop (𝓝 (F a (1 + b))⁻¹) := by
  simp only [Qd_lap (hd _) ha hb]
  exact grid_lim ha (by linarith) d hd hd1 hl

/-- **The limit measure**: `e^{-b} n₁(a,b) da db`, not yet with a density. -/
theorem exists_M : ∃ M : Measure (ℝ × ℝ), IsProbabilityMeasure M ∧ OnQ M ∧
    ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹ := by
  let d : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hd (k : ℕ) : 0 < d k := by simp only [d]; positivity
  have hd1 (k : ℕ) : d k ≤ 1 := by
    simp only [d]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have fin (k : ℕ) := Qd_fin (hd k)
  have F01 : F 0 1 = 1 := by rw [F_zero_left one_pos, Real.sqrt_one]
  have hm : Tendsto (fun k => (Qd (d k)).real univ) atTop (𝓝 1) := by
    have := Qd_lim le_rfl le_rfl d hd hd1 hl
    rw [add_zero, F01, inv_one] at this
    refine this.congr fun k => ?_
    simp [lap2]
  have pos (k : ℕ) : 0 < (Qd (d k)).real univ := by
    have : (Qd (d k)).real univ = lap2 (Qd (d k)) 0 0 := by simp [lap2]
    rw [this, Qd_lap (hd k) le_rfl le_rfl, add_zero, pgen_grid (hd k) le_rfl one_pos]
    exact mul_pos (Real.sqrt_pos.2 (hd k)) (Real.exp_pos _)
  let N : ℕ → Measure (ℝ × ℝ) := fun k => (Qd (d k) univ)⁻¹ • Qd (d k)
  have hN (k : ℕ) : IsProbabilityMeasure (N k) := by
    constructor
    simp only [N, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.inv_mul_cancel (fun h => ?_) (measure_ne_top _ _)
    have := pos k; rw [measureReal_def, h] at this; simp at this
  have lN (k : ℕ) (a b : ℝ) : lap2 (N k) a b = ((Qd (d k)).real univ)⁻¹ * lap2 (Qd (d k)) a b := by
    simp only [lap2, N]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl
  have lim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine q_exists (M := N) (c := fun a b => (F a (1 + b))⁻¹) (fun k => Measure.ae_smul_measure (Qd_onQ (hd k)) _)
    (fun a b ha hb => ?_) ?_ ?_
  · simp only [lN]
    have := (hm.inv₀ one_ne_zero).mul (Qd_lim ha hb d hd hd1 hl)
    simpa using this
  · have h1 := F_tendsto (α := 0) (β := 1) (l := atTop) (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (b := fun _ => (1 : ℝ) + 0)
      (.of_forall fun n => by positivity) (.of_forall fun n => by norm_num) (by norm_num) le_rfl zero_le_one lim0
      (by simp)
    have := h1.inv₀ (F_pos _ _).ne'
    rwa [F01, inv_one] at this
  · have h1 := F_tendsto (α := 0) (β := 1) (l := atTop) (a := fun _ : ℕ => (0 : ℝ))
      (b := fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))
      (.of_forall fun n => le_rfl) (.of_forall fun n => by positivity) (by norm_num) le_rfl zero_le_one
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add lim0)
    have := h1.inv₀ (F_pos _ _).ne'
    rwa [F01, inv_one] at this

end CriticalFK.P454
