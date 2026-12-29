import CriticalFK.P58Exponential
import IGBlueprint.Lib.N76_1ScalarReadings

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma test_integrable {K : Set ℂ} (hK : IsCompact K) {f : C(ℂ, ℝ)}
    (hf : NonnegTest K f) : Integrable f volume :=
  f.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hf.1)

lemma test_eq_zero {K : Set ℂ} {f : C(ℂ, ℝ)} (hf : NonnegTest K f)
    {x : ℂ} (hx : x ∉ K) : f x = 0 := by
  by_contra hh
  exact hx (hf.1 (subset_closure hh))

lemma measurable_circle (U : Window) :
    Measurable (fun p : Fld U × ℂ × ℝ => circle p.1 p.2.1 p.2.2) :=
  (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.neg.exp))

lemma measurable_circle_fixed_time (U : Window) (s : ℝ) :
    Measurable (fun p : Fld U × ℂ => circle p.1 p.2 s) := by
  let g : Fld U × ℂ → Fld U × ℂ × ℝ := fun p => (p.1, p.2, s)
  have hg : Measurable g :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have h := (measurable_circle U).comp hg
  exact h

lemma mass_increment_integrable (hA : A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {T : ℝ} (hT : a ≤ T) {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      f p.2 * incrementExponential a T p.1 p.2) ((S01.diskLaw z r).prod volume) ∧
    (∫ h, mass f (incrementExponential a T) h ∂S01.diskLaw z r) = ∫ x, f x := by
  let := diskLaw_probability z r
  have hm := measurable_circle_fixed_time (S01.diskWindow z r)
  have hi : Integrable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      f p.2 * incrementExponential a T p.1 p.2) ((S01.diskLaw z r).prod volume) := by
    have hj : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ =>
        f p.2 * incrementExponential a T p.1 p.2) :=
      (f.continuous.measurable.comp measurable_snd).mul
        ((((hm T).sub (hm a)).const_mul 2).sub_const (2 * (T - a))).exp
    apply (integrable_prod_iff' hj.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun x => by
        by_cases hx : x ∈ K
        · exact ((increment_exponential_law hA ha hT hx).1).const_mul (f x)
        · simp only [test_eq_zero hf hx, zero_mul]
          exact integrable_zero _ _ _
    · have he : (fun x => ∫ h : Fld (S01.diskWindow z r),
          ‖f x * incrementExponential a T h x‖ ∂S01.diskLaw z r) = f := by
        funext x
        have hn (h : Fld (S01.diskWindow z r)) :
            0 ≤ f x * incrementExponential a T h x :=
          mul_nonneg (hf.2 x) (Real.exp_pos _).le
        simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), integral_const_mul]
        by_cases hx : x ∈ K
        · rw [(increment_exponential_law hA ha hT hx).2, mul_one]
        · simp only [test_eq_zero hf hx, zero_mul]
      rw [he]
      exact test_integrable ha.2.1 hf
  refine ⟨hi, ?_⟩
  change (∫ h, (∫ x, f x * incrementExponential a T h x) ∂S01.diskLaw z r) = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [integral_const_mul]
    by_cases hx : x ∈ K
    · rw [(increment_exponential_law hA ha hT hx).2, mul_one]
    · simp only [test_eq_zero hf hx, zero_mul]

/-- The killed remainder has an exponentially decaying mean at each fixed δ>0. -/
theorem subcriticalRemainder_of_splitting (hA : S31.A2_BrownianSplitting) :
    S31.D4_SubcriticalRemainder := by
  intro z r K a ha b hb δ hδ f hf
  let := diskLaw_probability z r
  let c := ∫ x, f x
  let F : ℝ → Fld (S01.diskWindow z r) → ℝ := fun T h =>
    mass f (fun h x => if aliveEvent b a T h x then
      exponential (2 - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0) h
  have hn (T : ℝ) (h : Fld (S01.diskWindow z r)) : 0 ≤ F T h := by
    apply integral_nonneg
    intro x
    apply mul_nonneg (hf.2 x)
    dsimp only
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · exact le_rfl
  have hbound : ∀ᶠ T : ℝ in atTop,
      (∫ h, F T h ∂S01.diskLaw z r) ≤
        Real.exp (2 * b + 2 * a - δ * b - δ ^ 2 * T / 2) * c := by
    filter_upwards [eventually_ge_atTop a] with T hT
    obtain ⟨hi, he⟩ := mass_increment_integrable hA ha hT hf
    calc
      (∫ h, F T h ∂S01.diskLaw z r) ≤
          ∫ h, Real.exp (2 * b + 2 * a - δ * b - δ ^ 2 * T / 2) *
            mass f (incrementExponential a T) h ∂S01.diskLaw z r := by
        apply integral_mono_of_nonneg (ae_of_all _ (hn T))
          (hi.integral_prod_left.const_mul _)
        filter_upwards [hi.prod_right_ae] with h hh
        change (∫ x, f x * (if aliveEvent b a T h x then exponential (2 - δ) T h x *
          Real.exp (-2 * δ * deficit b h x T) else 0)) ≤ _
        change _ ≤ Real.exp (2 * b + 2 * a - δ * b - δ ^ 2 * T / 2) *
          (∫ x, f x * incrementExponential a T h x)
        rw [← integral_const_mul]
        apply integral_mono_of_nonneg (ae_of_all _ fun x => by
          apply mul_nonneg (hf.2 x)
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          · exact le_rfl) (hh.const_mul _)
        exact ae_of_all _ fun x => by
          simpa only [mul_left_comm] using
            mul_le_mul_of_nonneg_left (killed_remainder_bound b δ a T h x hδ.1.le hT) (hf.2 x)
      _ = _ := by rw [integral_const_mul, he]
  have hl : Tendsto (fun T : ℝ =>
      Real.exp (2 * b + 2 * a - δ * b - δ ^ 2 * T / 2) * c) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ => δ ^ 2 / 2 * T) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos (sq_pos_of_pos hδ.1) (by norm_num))
    have hh : Tendsto (fun T : ℝ => 2 * b + 2 * a - δ * b - (δ ^ 2 / 2 * T))
        atTop atBot := by
      apply tendsto_atBot.2
      intro d
      filter_upwards [(tendsto_atTop.1 ht) (2 * b + 2 * a - δ * b - d)] with T hT
      linarith
    have he := Real.tendsto_exp_atBot.comp hh
    have he' : Tendsto (fun T : ℝ => Real.exp (2 * b + 2 * a - δ * b - δ ^ 2 * T / 2))
        atTop (𝓝 0) := by convert he using 1 <;> ext T <;> congr 1 <;> ring
    simpa using he'.mul_const c
  exact squeeze_zero' (Eventually.of_forall fun T => integral_nonneg (hn T)) hbound hl

end CriticalFK.P58
