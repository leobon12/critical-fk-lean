import CriticalFK.P454Walk
import CriticalFK.P454Exp

/-! P454, step 3: the walk whose steps are Cauchy variables at independent random times with law `E` on `(0,∞)`. With
`g s = ∫ e^{-sτ} E(dτ)`: `∑ z^n lap_a P_n = exp ∫ -log (1 - z g(a u)) W(du)`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 P34

/-- `τ * C`, `τ` with law `E`, `C` standard Cauchy. -/
def mix (E : Measure ℝ) : Measure ℝ := (E.prod (cauchyMeasure 0 1)).map fun p => p.1 * p.2

def times (E : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => times E n ∗ E

def gen (E : Measure ℝ) (s : ℝ) : ℝ := lap s E

instance (E : Measure ℝ) [IsProbabilityMeasure E] : IsProbabilityMeasure (mix E) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

instance (E : Measure ℝ) [IsProbabilityMeasure E] (n : ℕ) : IsProbabilityMeasure (times E n) := by
  induction n with
  | zero => unfold times; infer_instance
  | succ n ih => unfold times; infer_instance

variable {E : Measure ℝ} [IsProbabilityMeasure E]

lemma lap_times (s : ℝ) (n : ℕ) : lap s (times E n) = gen E s ^ n := by
  induction n with
  | zero => simp [lap, times]
  | succ n ih => rw [times, lap, expInt_conv, pow_succ, ← ih]; rfl

lemma times_nonneg (hE : ∀ᵐ x ∂E, 0 < x) (n : ℕ) : ∀ᵐ x ∂(times E n), 0 ≤ x := by
  induction n with
  | zero => unfold times; rw [ae_dirac_iff measurableSet_Ici]
  | succ n ih =>
    unfold times
    exact ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici ih hE fun _ _ h h' => add_nonneg h (le_of_lt h')

lemma times_pos (hE : ∀ᵐ x ∂E, 0 < x) (n : ℕ) : ∀ᵐ x ∂(times E (n + 1)), 0 < x := by
  unfold times
  exact ae_conv (r := fun x => 0 < x) measurableSet_Ioi (times_nonneg hE n) hE
    fun _ _ h h' => add_pos_of_nonneg_of_pos h h'

lemma cf_mix (hE : ∀ᵐ x ∂E, 0 ≤ x) (t : ℝ) : charFun (mix E) t = (lap |t| E : ℂ) := by
  rw [charFun_apply_real, mix, integral_map (by fun_prop) (by fun_prop), integral_prod _ (by
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]), lap, ← integral_complex_ofReal]
  refine integral_congr_ae (hE.mono fun x hx => ?_)
  have h := F04.cauchy_characteristic 1 (t * x)
  rw [charFun_apply_real] at h
  dsimp only
  have e : (fun y : ℝ => Complex.exp (t * ((x * y : ℝ) : ℂ) * Complex.I)) =
      fun y : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * y * Complex.I) := by
    funext y; congr 1; push_cast; ring
  rw [e, h, abs_mul, abs_of_nonneg hx]
  push_cast; congr 1; simp

lemma mix_pow (hE : ∀ᵐ x ∂E, 0 < x) (n : ℕ) : killed (mix E) univ n = mix (times E n) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [cf_killed_univ, cf_mix (hE.mono fun _ => le_of_lt), cf_mix (times_nonneg hE n), lap_times]
  push_cast; rfl

lemma mix_neg (hE : ∀ᵐ x ∂E, 0 < x) : (mix E).map (fun x => -x) = mix E := by
  have : IsProbabilityMeasure ((mix E).map (fun x => -x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [cf_neg, cf_mix (hE.mono fun _ => le_of_lt), cf_mix (hE.mono fun _ => le_of_lt), abs_neg]

omit [IsProbabilityMeasure E] in
lemma mix_atom (hE : ∀ᵐ x ∂E, 0 < x) (y : ℝ) : mix E {y} = 0 := by
  rw [mix, Measure.map_apply (by fun_prop) (measurableSet_singleton y),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * p.2) (measurableSet_singleton y)),
    lintegral_eq_zero_iff (measurable_measure_prodMk_left
      ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * p.2) (measurableSet_singleton y)))]
  filter_upwards [hE] with x hx
  refine measure_mono_null (t := {y / x}) (fun u hu => ?_) (cauchy_singleton _)
  have : x * u = y := hu
  simp only [mem_singleton_iff]; rw [← this]; field_simp

lemma conv_atom {m μ : Measure ℝ} [SFinite μ] (h : ∀ y, μ {y} = 0) (x : ℝ) : (m ∗ μ) {x} = 0 := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_singleton x),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2) (measurableSet_singleton x))]
  refine (lintegral_congr fun z => ?_).trans lintegral_zero
  refine measure_mono_null (t := {x - z}) (fun u hu => ?_) (h _)
  have : z + u = x := hu
  simp only [mem_singleton_iff]; linarith

lemma killed_atom (hE : ∀ᵐ x ∂E, 0 < x) (n : ℕ) : killed (mix E) (Ici 0) (n + 1) {0} = 0 := by
  unfold killed
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (conv_atom (mix_atom hE) 0)) zero_le

lemma gen_mem (hE : ∀ᵐ x ∂E, 0 < x) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gen E s ∧ gen E s ≤ 1 :=
  lap_mem hs (by simp) (hE.mono fun _ => le_of_lt)

lemma gen_meas : Measurable (gen E) := by
  unfold gen lap
  have : StronglyMeasurable (Function.uncurry fun (s x : ℝ) => Real.exp (-s * x)) :=
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- The one-sided transform of the `k+1`-fold step. -/
lemma half_mix (hE : ∀ᵐ x ∂E, 0 < x) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    half (mix E) a k = ∫ u, gen E (a * u) ^ (k + 1) ∂W := by
  rw [half, mix_pow hE, mix, ← integral_indicator measurableSet_Ici, integral_map (by fun_prop)
    (((by fun_prop : Measurable fun x : ℝ => Real.exp (-a * x)).indicator measurableSet_Ici).aestronglyMeasurable)]
  have hb : Integrable (fun p : ℝ × ℝ => (Ici (0 : ℝ)).indicator (fun x => Real.exp (-a * x)) (p.1 * p.2))
      ((times E (k + 1)).prod (cauchyMeasure 0 1)) := by
    refine Integrable.of_bound (C := 1) (((by fun_prop : Measurable fun x : ℝ => Real.exp (-a * x)).indicator
      measurableSet_Ici).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases h : p.1 * p.2 ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ p.1 * p.2 := h
      nlinarith
    · rw [indicator_of_notMem h]; simp
  rw [integral_prod_symm _ hb, W, ← integral_indicator measurableSet_Ioi]
  have hz : ∀ᵐ u ∂cauchyMeasure 0 1, u ≠ 0 := by rw [ae_iff]; simpa using cauchy_singleton 0
  refine integral_congr_ae (hz.mono fun u hu => ?_)
  dsimp only
  rcases lt_or_gt_of_ne hu with h | h
  · rw [indicator_of_notMem (by simpa using h.le)]
    rw [integral_congr_ae (g := fun _ => 0) ((times_pos hE k).mono fun x hx => ?_), integral_zero]
    dsimp only
    exact indicator_of_notMem (by simpa using mul_neg_of_pos_of_neg hx h) _
  · rw [indicator_of_mem (by simpa using h), ← lap_times, lap]
    refine integral_congr_ae ((times_pos hE k).mono fun x hx => ?_)
    dsimp only
    rw [indicator_of_mem (by simpa using (mul_pos hx h).le)]
    congr 1; ring

/-- Generating function of the killed walk. -/
def pgen (E : Measure ℝ) (a z : ℝ) : ℝ := ∑' n, lap a (killed (mix E) (Ici 0) n) * z ^ n

theorem pgen_eq (hE : ∀ᵐ x ∂E, 0 < x) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z < 1) :
    pgen E a z = Real.exp (∫ u, -Real.log (1 - z * gen E (a * u)) ∂W) := by
  have hza : |z| < 1 := by rwa [abs_of_nonneg hz]
  rw [pgen, spitzer ha hza]
  congr 1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hza
  have hg (u : ℝ) (hu : 0 < u) := gen_mem hE (mul_nonneg ha hu.le)
  have hm (k : ℕ) : AEStronglyMeasurable (fun u => z ^ (k + 1) / (k + 1) * gen E (a * u) ^ (k + 1)) W :=
    (((gen_meas.comp (by fun_prop : Measurable fun u => a * u)).pow_const _).const_mul _).aestronglyMeasurable
  have hle (k : ℕ) (u : ℝ) (hu : 0 < u) :
      ‖z ^ (k + 1) / (k + 1) * gen E (a * u) ^ (k + 1)‖ ≤ z ^ (k + 1) / (k + 1) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (hg u hu).1 _))]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hg u hu).1 (hg u hu).2)
  have hI := hasSum_integral_of_dominated_convergence (μ := W)
    (F := fun (k : ℕ) u => z ^ (k + 1) / (k + 1) * gen E (a * u) ^ (k + 1))
    (f := fun u => -Real.log (1 - z * gen E (a * u)))
    (fun (k : ℕ) _ => z ^ (k + 1) / ((k : ℝ) + 1)) hm (fun k => W_pos.mono fun u hu => hle k u hu)
    (ae_of_all _ fun u => hs.summable) (integrable_const _)
    (W_pos.mono fun u hu => by
      have h1 : |z * gen E (a * u)| < 1 := by
        rw [abs_of_nonneg (mul_nonneg hz (hg u hu).1)]
        exact (mul_le_of_le_one_right hz (hg u hu).2).trans_lt hz1
      have e : (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) * gen E (a * u) ^ (k + 1)) =
          fun k : ℕ => (z * gen E (a * u)) ^ (k + 1) / ((k : ℝ) + 1) := by funext k; rw [mul_pow]; ring
      rw [e]; exact Real.hasSum_pow_div_log_of_abs_lt_one h1)
  rw [← hI.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [half_mix hE ha, integral_const_mul]

end CriticalFK.P454
