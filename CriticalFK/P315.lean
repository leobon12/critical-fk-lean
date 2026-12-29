import CriticalFK.S14StatementsArea
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Total area of a bounded perturbation (L7.27a) and density of its normalization (L7.27b)

`perturbationArea μ g` is the moment generating function of `2 g`, so the calculus is that of
`Mathlib.Probability.Moments.MGFAnalytic`. The density follows from the one-dimensional area formula
on the two sets where the derivative has a fixed sign.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P315
open CriticalFK.S14

section Area
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {g : Z → ℝ}

theorem area_eq_mgf (μ : Measure Z) (g : Z → ℝ) :
    perturbationArea μ g = mgf (fun z => 2 * g z) μ := by
  funext u
  simp only [perturbationArea, mgf]
  congr 1; funext z; congr 1; ring

theorem integrable_pow_exp [IsFiniteMeasure μ] (hg : Measurable g)
    (hb : ∃ M : ℝ, ∀ z, |g z| ≤ M) (k : ℕ) (u : ℝ) :
    Integrable (fun z => (2 * g z) ^ k * Real.exp (2 * u * g z)) μ := by
  obtain ⟨M, hM⟩ := hb
  refine Integrable.of_bound (C := (2 * M) ^ k * Real.exp (2 * |u| * M))
    (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  have h1 : |2 * g z| ≤ 2 * M := by
    rw [abs_mul, abs_two]; linarith [hM z]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 k) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (pow_nonneg ((abs_nonneg _).trans h1) k)
  calc 2 * u * g z ≤ |2 * u * g z| := le_abs_self _
    _ = 2 * |u| * |g z| := by rw [abs_mul, abs_mul, abs_two]
    _ ≤ 2 * |u| * M := mul_le_mul_of_nonneg_left (hM z) (by positivity)

theorem mem_interior [IsFiniteMeasure μ] (hg : Measurable g)
    (hb : ∃ M : ℝ, ∀ z, |g z| ≤ M) (u : ℝ) :
    u ∈ interior (integrableExpSet (fun z => 2 * g z) μ) := by
  have : integrableExpSet (fun z => 2 * g z) μ = univ := by
    refine eq_univ_of_forall fun t => ?_
    have h := integrable_pow_exp (μ := μ) hg hb 0 t
    simp only [pow_zero, one_mul] at h
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    change Real.exp _ = Real.exp _
    congr 1; ring
  rw [this, interior_univ]; exact mem_univ u

theorem iteratedDeriv_area [IsFiniteMeasure μ] (hg : Measurable g)
    (hb : ∃ M : ℝ, ∀ z, |g z| ≤ M) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (perturbationArea μ g) u =
      ∫ z, (2 * g z) ^ k * Real.exp (2 * u * g z) ∂μ := by
  rw [area_eq_mgf, iteratedDeriv_mgf (mem_interior hg hb u)]
  congr 1; funext z
  change (2 * g z) ^ k * Real.exp (u * (2 * g z)) = _
  rw [show u * (2 * g z) = 2 * u * g z by ring]

theorem deriv2_area [IsFiniteMeasure μ] (hg : Measurable g)
    (hb : ∃ M : ℝ, ∀ z, |g z| ≤ M) (u : ℝ) :
    deriv (deriv (perturbationArea μ g)) u =
      4 * ∫ z, g z ^ 2 * Real.exp (2 * u * g z) ∂μ := by
  have h := iteratedDeriv_area (μ := μ) hg hb 2 u
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  rw [h, ← integral_const_mul]
  congr 1; funext z; ring

end Area

/-- L7.27a without hypotheses. -/
theorem L7_27a_of : CriticalFK.S14.L7_27a := by
  intro Z _ _ _ μ _ g hc hb hne hsupp
  have hg : Measurable g := hc.measurable
  obtain ⟨z₀, hz₀⟩ := hne
  have hpos2 : ∀ u, 0 < deriv (deriv (perturbationArea μ g)) u := by
    intro u
    rw [deriv2_area hg hb u]
    have hi : Integrable (fun z => g z ^ 2 * Real.exp (2 * u * g z)) μ := by
      refine ((integrable_pow_exp (μ := μ) hg hb 2 u).const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun z => ?_)
      change 1 / 4 * ((2 * g z) ^ 2 * _) = _
      ring
    refine mul_pos (by norm_num) ((integral_pos_iff_support_of_nonneg
      (fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hi).2 ?_)
    have hs : Function.support (fun z => g z ^ 2 * Real.exp (2 * u * g z)) = {z | g z ≠ 0} := by
      ext z; simp [Real.exp_ne_zero]
    rw [hs]
    exact hsupp _ (isOpen_ne_fun hc continuous_const) ⟨z₀, hz₀⟩
  have han : AnalyticOnNhd ℝ (perturbationArea μ g) univ := by
    intro u _
    rw [area_eq_mgf]
    exact analyticAt_mgf (mem_interior hg hb u)
  refine ⟨fun u => ?_, han, fun k u => ⟨integrable_pow_exp hg hb k u, iteratedDeriv_area hg hb k u⟩,
    deriv2_area hg hb, hpos2, ?_⟩
  · have hμ : μ ≠ 0 := by
      rintro rfl
      exact absurd (hsupp univ isOpen_univ ⟨z₀, mem_univ _⟩) (by simp)
    rw [area_eq_mgf]
    exact mgf_pos' hμ (interior_subset (s := integrableExpSet _ μ) (mem_interior hg hb u))
  · refine strictConvexOn_of_deriv2_pos' convex_univ ?_ fun u _ => ?_
    · exact fun u hu => (han u hu).continuousAt.continuousWithinAt
    · simpa using hpos2 u

/-- One-dimensional area formula: an injective map with nonzero derivative on `s` pulls null
sets back to null sets. -/
theorem null_of_image_null {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hinj : InjOn f s)
    (hne : ∀ x ∈ s, f' x ≠ 0) (hf' : Measurable f') (h0 : volume (f '' s) = 0) :
    volume s = 0 := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs hf hinj (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, h0, mul_zero] at h
  have h := (setLIntegral_eq_zero_iff hs (by fun_prop)).1 h.symm
  have : ∀ᵐ x ∂volume, x ∉ s := by
    filter_upwards [h] with x hx hxs
    have := hx hxs
    rw [ENNReal.ofReal_eq_zero] at this
    exact hne x hxs (abs_nonpos_iff.1 this)
  simpa [ae_iff] using this

/-- The normalizing constant of a positive function with positive second derivative pulls
Lebesgue null sets back to Lebesgue null sets. -/
theorem quasi {A : ℝ → ℝ} (hA : Differentiable ℝ A) (hpos : ∀ u, 0 < A u)
    (hmono : StrictMono (deriv A)) {N : Set ℝ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    volume ((fun u => -(Real.log (A u)) / 2) ⁻¹' N) = 0 := by
  set F : ℝ → ℝ := fun u => -(Real.log (A u)) / 2 with hF
  have hFm : Measurable F := by
    have := hA.continuous.measurable
    fun_prop
  have hd : ∀ u, HasDerivAt F (-(deriv A u / A u) / 2) u := fun u =>
    (((hA u).hasDerivAt.log (hpos u).ne').neg).div_const 2
  have hdm : Measurable fun u => -(deriv A u / A u) / 2 := by
    have := hA.continuous.measurable
    have := measurable_deriv A
    fun_prop
  have hFA : ∀ x y, F x = F y → A x = A y := fun x y h =>
    Real.log_injOn_pos (hpos x) (hpos y) (by simp only [hF] at h; linarith)
  have mv : ∀ x y, x < y → ∃ c ∈ Ioo x y, deriv A c * (y - x) = A y - A x := fun x y hxy => by
    obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope A hxy hA.continuous.continuousOn
      hA.differentiableOn
    exact ⟨c, hc, by rw [h, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']⟩
  have key : ∀ s : Set ℝ, MeasurableSet s → s ⊆ F ⁻¹' N → InjOn A s →
      (∀ x ∈ s, deriv A x ≠ 0) → volume s = 0 := fun s hs hsN hi hne =>
    null_of_image_null hs (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx y hy h => hi hx hy (hFA x y h))
      (fun x hx => by
        have := div_ne_zero (hne x hx) (hpos x).ne'
        exact div_ne_zero (neg_ne_zero.2 this) two_ne_zero)
      hdm (measure_mono_null (image_subset_iff.2 hsN) h0)
  have hp : volume (F ⁻¹' N ∩ {x | 0 < deriv A x}) = 0 := by
    refine key _ ((hFm hN).inter (measurableSet_lt measurable_const (measurable_deriv A)))
      inter_subset_left (StrictMonoOn.injOn ?_) fun x hx => ne_of_gt hx.2
    intro x hx y _ hxy
    obtain ⟨c, hc, h⟩ := mv x y hxy
    have h1 : 0 < deriv A c := lt_trans hx.2 (hmono hc.1)
    have := mul_pos h1 (sub_pos.2 hxy)
    linarith
  have hn : volume (F ⁻¹' N ∩ {x | deriv A x < 0}) = 0 := by
    refine key _ ((hFm hN).inter (measurableSet_lt (measurable_deriv A) measurable_const))
      inter_subset_left (StrictAntiOn.injOn ?_) fun x hx => ne_of_lt hx.2
    intro x _ y hy hxy
    obtain ⟨c, hc, h⟩ := mv x y hxy
    have h1 : deriv A c < 0 := lt_trans (hmono hc.2) hy.2
    have := mul_neg_of_neg_of_pos h1 (sub_pos.2 hxy)
    linarith
  have hz : volume {x | deriv A x = 0} = 0 :=
    Set.Subsingleton.measure_zero (fun x hx y hy => hmono.injective (hx.trans hy.symm)) _
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_union_null hp hn) hz)
  rcases lt_trichotomy (deriv A x) 0 with h | h | h
  · exact Or.inl (Or.inr ⟨hx, h⟩)
  · exact Or.inr h
  · exact Or.inl (Or.inl ⟨hx, h⟩)

/-- L7.27b without hypotheses. -/
theorem L7_27b_of : CriticalFK.S14.L7_27b := by
  intro Z _ _ _ μ _ g hc hb hne hsupp m m' v v' hv hv'
  obtain ⟨hpos, han, -, -, h2, -⟩ := L7_27a_of Z μ g hc hb hne hsupp
  have hd : Differentiable ℝ (perturbationArea μ g) := fun u =>
    (han u (mem_univ u)).differentiableAt
  have hE : oldConstant μ g = fun u => -(Real.log (perturbationArea μ g u)) / 2 := by
    funext u; simp [oldConstant, areaConstant, hpos u]
  have hm : Measurable (oldConstant μ g) := by
    rw [hE]
    have := hd.continuous.measurable
    fun_prop
  have hac : (gaussianReal m v).map (oldConstant μ g) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply hm hN]
    refine gaussianReal_absolutelyContinuous m hv.ne' ?_
    rw [hE]
    exact quasi hd hpos (strictMono_of_deriv_pos h2) hN h0
  refine ⟨hm, hac, ?_⟩
  have hmap : ((gaussianReal m v).prod (gaussianReal m' v')).map
      (fun p => (p.2, oldConstant μ g p.1)) =
      (gaussianReal m' v').prod ((gaussianReal m v).map (oldConstant μ g)) := by
    have h := Measure.map_prod_map (gaussianReal m' v') (gaussianReal m v)
      measurable_id hm
    rw [Measure.map_id] at h
    have hh : Measurable (fun p : ℝ × ℝ => (p.2, oldConstant μ g p.1)) :=
      measurable_snd.prodMk (hm.comp measurable_fst)
    have hs : (fun p : ℝ × ℝ => (p.2, oldConstant μ g p.1)) ∘ Prod.swap =
        Prod.map id (oldConstant μ g) := rfl
    rw [h, ← Measure.prod_swap, Measure.map_map hh measurable_swap, hs]
  rw [hmap]
  exact (gaussianReal_absolutelyContinuous m' hv'.ne').prod hac

end CriticalFK.P315

#print axioms CriticalFK.P315.L7_27a_of
#print axioms CriticalFK.P315.L7_27b_of
