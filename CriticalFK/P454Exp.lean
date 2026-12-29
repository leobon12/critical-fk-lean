import CriticalFK.P34Cauchy

/-! P454, step 2: the exponent `F α β = exp ∫_0^∞ log (β + α u) du / (π (1+u²))`: symmetric, homogeneous of degree 1/2,
`F α 0 = √α`, `F 0 β = √β`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P454

/-- The positive half of the Cauchy law. -/
def W : Measure ℝ := (cauchyMeasure 0 1).restrict (Ioi 0)

instance : IsFiniteMeasure W := by unfold W; infer_instance

lemma W_pos : ∀ᵐ u ∂W, 0 < u := ae_restrict_mem measurableSet_Ioi

lemma W_mass : W.real univ = 1 / 2 := by
  rw [W, measureReal_def, Measure.restrict_apply_univ]; exact P34.cauchy_Ioi

/-- The density. -/
def wd (u : ℝ) : ℝ := Real.pi⁻¹ * (1 + u ^ 2)⁻¹

lemma wd_pos (u : ℝ) : 0 < wd u := by unfold wd; positivity

lemma W_lint {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂W = ∫⁻ u in Ioi 0, ENNReal.ofReal (wd u) * f u := by
  rw [W, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 1) hf]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply, cauchyPDF, cauchyPDFReal, wd]
  congr 2
  simp [add_comm]

lemma inv_image : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact inv_pos.2 (show 0 < y from hy)
  · intro hx; exact ⟨x⁻¹, inv_pos.2 (show 0 < x from hx), inv_inv x⟩

/-- `u ↦ 1/u` keeps the law. -/
lemma W_inv : W.map (fun u => u⁻¹) = W := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_inv, W_lint (f := fun u => f u⁻¹) (hf.comp measurable_inv), W_lint hf]
  conv_rhs => rw [← inv_image]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt) (inv_injective.injOn)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : 0 < u := hu
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  rw [abs_neg, abs_of_pos (by positivity)]
  unfold wd; field_simp; ring

lemma int_inv (f : ℝ → ℝ) (hf : AEStronglyMeasurable f W) : ∫ u, f u⁻¹ ∂W = ∫ u, f u ∂W := by
  conv_rhs => rw [← W_inv]
  rw [integral_map measurable_inv.aemeasurable (by rw [W_inv]; exact hf)]

lemma sqrt_int : Integrable (fun u : ℝ => √u) W := by
  refine (P34.integrable_sqrt.restrict (s := Ioi 0)).congr ?_
  filter_upwards [W_pos] with u hu
  rw [max_eq_right hu.le]

lemma sqrt_inv_int : Integrable (fun u : ℝ => √u⁻¹) W := by
  have h := sqrt_int
  rw [← W_inv] at h
  exact h.comp_measurable measurable_inv

lemma log_int : Integrable Real.log W := by
  refine ((sqrt_int.add sqrt_inv_int).const_mul 2).mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [W_pos] with u hu
  have h1 : Real.log u ≤ 2 * √u := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu)
    rw [Real.log_sqrt hu.le] at this; linarith
  have h2 : -Real.log u ≤ 2 * √u⁻¹ := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (inv_pos.2 hu))
    rw [Real.log_sqrt (inv_pos.2 hu).le, Real.log_inv] at this; linarith
  have h3 := Real.sqrt_nonneg u
  have h4 := Real.sqrt_nonneg u⁻¹
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor <;> linarith

lemma log_zero : ∫ u, Real.log u ∂W = 0 := by
  have h := int_inv Real.log Real.measurable_log.aestronglyMeasurable
  simp only [Real.log_inv, integral_neg] at h
  linarith

lemma log_meas (α β : ℝ) : AEStronglyMeasurable (fun u => Real.log (β + α * u)) W :=
  (Real.measurable_log.comp (by fun_prop : Measurable fun u : ℝ => β + α * u)).aestronglyMeasurable

/-- The common bound of all logarithms. -/
lemma log_bound {α β u : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) (hu : 0 < u) :
    |Real.log (β + α * u)| ≤ |Real.log (max α β)| + Real.log 2 + |Real.log u| := by
  set s := max α β
  have hs : 0 < s := by
    rcases hα.eq_or_lt with h' | h'
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left h'
  have hv : 0 < β + α * u := by
    rcases hα.eq_or_lt with h' | h'
    · rw [← h']; nlinarith
    · positivity
  have hup : β + α * u ≤ s * (2 * max 1 u) := by
    have h1 : β ≤ s * max 1 u := (le_max_right α β).trans (le_mul_of_one_le_right hs.le (le_max_left _ _))
    have h2 : α * u ≤ s * max 1 u := mul_le_mul (le_max_left _ _) (le_max_right _ _) hu.le hs.le
    linarith
  have hlo : s * min 1 u ≤ β + α * u := by
    rcases le_total α β with h' | h'
    · have : s = β := max_eq_right h'
      rw [this]
      have : β * min 1 u ≤ β * 1 := by gcongr; exact min_le_left _ _
      nlinarith
    · have : s = α := max_eq_left h'
      rw [this]
      have : α * min 1 u ≤ α * u := by gcongr; exact min_le_right _ _
      linarith
  have h1 := Real.log_le_log hv hup
  have h2 := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul hs.ne' (by positivity), Real.log_mul two_ne_zero (by positivity)] at h1
  rw [Real.log_mul hs.ne' (by positivity)] at h2
  have h3 : Real.log (max 1 u) ≤ |Real.log u| := by
    rcases le_total 1 u with h | h
    · rw [max_eq_right h]; exact le_abs_self _
    · rw [max_eq_left h]; simp
  have h4 : -|Real.log u| ≤ Real.log (min 1 u) := by
    rcases le_total 1 u with h | h
    · rw [min_eq_left h]; simp
    · rw [min_eq_right h]; exact neg_abs_le _
  have h5 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  have h6 := le_abs_self (Real.log s)
  have h7 := neg_abs_le (Real.log s)
  rw [abs_le]; constructor <;> linarith

lemma bound_int (c : ℝ) : Integrable (fun u => c + Real.log 2 + |Real.log u|) W :=
  (integrable_const _).add log_int.abs

lemma ell_int {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) :
    Integrable (fun u => Real.log (β + α * u)) W := by
  refine (bound_int |Real.log (max α β)|).mono' (log_meas _ _) ?_
  filter_upwards [W_pos] with u hu
  exact log_bound hα hβ h hu

/-- The exponent. -/
def F (α β : ℝ) : ℝ := Real.exp (∫ u, Real.log (β + α * u) ∂W)

lemma F_pos (α β : ℝ) : 0 < F α β := Real.exp_pos _

lemma F_zero_right {α : ℝ} (hα : 0 < α) : F α 0 = √α := by
  have : ∫ u, Real.log (0 + α * u) ∂W = 1 / 2 * Real.log α := by
    rw [integral_congr_ae (g := fun u => Real.log α + Real.log u) (by
      filter_upwards [W_pos] with u hu
      rw [zero_add, Real.log_mul hα.ne' hu.ne']), integral_add (integrable_const _) log_int, log_zero,
      integral_const, W_mass]
    simp
  rw [F, this, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hα, mul_comm]

lemma F_zero_left {β : ℝ} (hβ : 0 < β) : F 0 β = √β := by
  have : ∫ u, Real.log (β + 0 * u) ∂W = 1 / 2 * Real.log β := by
    simp only [zero_mul, add_zero, integral_const, W_mass, smul_eq_mul]
  rw [F, this, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hβ, mul_comm]

lemma F_symm {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) : F α β = F β α := by
  unfold F; congr 1
  rw [← int_inv (fun u => Real.log (α + β * u)) (log_meas _ _)]
  have e : (fun u => Real.log (β + α * u)) =ᵐ[W] fun u => Real.log u + Real.log (α + β * u⁻¹) := by
    filter_upwards [W_pos] with u hu
    have : 0 < α + β * u⁻¹ := by
      rcases hα.eq_or_lt with h' | h'
      · have : 0 < β := by linarith
        rw [← h']; positivity
      · positivity
    rw [← Real.log_mul hu.ne' this.ne']; congr 1; field_simp; ring
  have h2 : Integrable (fun u => Real.log (α + β * u⁻¹)) W := by
    have := ell_int hβ hα (by linarith)
    rw [← W_inv] at this
    exact this.comp_measurable measurable_inv
  rw [integral_congr_ae e, integral_add log_int h2, log_zero, zero_add]

lemma F_smul {t α β : ℝ} (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) :
    F (t * α) (t * β) = √t * F α β := by
  have e : (fun u => Real.log (t * β + t * α * u)) =ᵐ[W] fun u => Real.log t + Real.log (β + α * u) := by
    filter_upwards [W_pos] with u hu
    have : 0 < β + α * u := by
      rcases hα.eq_or_lt with h' | h'
      · rw [← h']; nlinarith
      · positivity
    rw [← Real.log_mul ht.ne' this.ne']; congr 1; ring
  unfold F
  rw [integral_congr_ae e, integral_add (integrable_const _) (ell_int hα hβ h), Real.exp_add, integral_const, W_mass]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]; simp

lemma F_mono {α β α' β' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) (h1 : α ≤ α') (h2 : β ≤ β') :
    F α β ≤ F α' β' := by
  refine Real.exp_le_exp.2 (integral_mono_ae (ell_int hα hβ h)
    (ell_int (hα.trans h1) (hβ.trans h2) (by linarith)) ?_)
  filter_upwards [W_pos] with u hu
  refine Real.log_le_log ?_ (by gcongr)
  rcases hα.eq_or_lt with h' | h'
  · rw [← h']; nlinarith
  · positivity

lemma sqrt_le_F_left {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : √α ≤ F α β := by
  rw [← F_zero_right hα]; exact F_mono hα.le le_rfl (by linarith) le_rfl hβ

lemma sqrt_le_F_right {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) : √β ≤ F α β := by
  rw [← F_zero_left hβ]; exact F_mono le_rfl hβ.le (by linarith) hα le_rfl

lemma F_measurable : Measurable fun p : ℝ × ℝ => F p.1 p.2 := by
  unfold F
  refine Real.measurable_exp.comp ?_
  have : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) => Real.log (p.2 + p.1 * u)) :=
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- Sequential continuity on the closed quadrant without the corner. -/
lemma F_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ} {α β : ℝ} (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hb : ∀ᶠ i in l, 0 ≤ b i) (h : 0 < α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (la : Tendsto a l (𝓝 α)) (lb : Tendsto b l (𝓝 β)) :
    Tendsto (fun i => F (a i) (b i)) l (𝓝 (F α β)) := by
  have hs : 0 < max α β := by
    rcases hα.eq_or_lt with h' | h'
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left h'
  have hm : Tendsto (fun i => |Real.log (max (a i) (b i))|) l (𝓝 |Real.log (max α β)|) :=
    ((la.max lb).log hs.ne').abs
  refine (Real.continuous_exp.tendsto _).comp ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => |Real.log (max α β)| + 1 + Real.log 2 + |Real.log u|) (.of_forall fun i => log_meas _ _) ?_
    (bound_int _) ?_
  · filter_upwards [ha, hb, hm.eventually_le_const (lt_add_one _), (la.add lb).eventually_const_lt h] with i h1 h2 h3 h4
    filter_upwards [W_pos] with u hu
    have := log_bound h1 h2 h4 hu
    rw [Real.norm_eq_abs]; linarith
  · filter_upwards [W_pos] with u hu
    refine (lb.add (la.mul_const u)).log ?_
    rcases hα.eq_or_lt with h' | h'
    · rw [← h']; have : 0 < β := by linarith
      simp only [zero_mul, add_zero]; exact this.ne'
    · positivity

end CriticalFK.P454
