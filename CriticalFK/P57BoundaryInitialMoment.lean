import CriticalFK.P57BoundaryGaussian

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

def initialWeight (b n δ β : ℝ) : ℝ :=
  Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * n / 2) *
    weight δ (max 0 (b + criticalExponent * n - β))

lemma measurable_initialWeight (b n δ : ℝ) : Measurable (initialWeight b n δ) := by
  apply Measurable.mul
  · fun_prop
  · exact (continuous_weight δ).measurable.comp
      (measurable_const.max (measurable_const.sub measurable_id))

lemma initialWeight_nonneg {b n δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) :
    0 ≤ initialWeight b n δ β :=
  mul_nonneg (Real.exp_pos _).le (weight_bounds hδ (le_max_left _ _)).1

lemma circle_exp_shift (hA : S31.A1_ExactCovariance)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {n : ℝ} (hn : t₀ ≤ n) {x : ℝ} (hx : x ∈ K) (t c : ℝ) :
    Integrable (fun h => Real.exp (t * circle h x n - c)) (S01.diskLaw z r) ∧
      (∫ h, Real.exp (t * circle h x n - c) ∂S01.diskLaw z r) =
        Real.exp (t ^ 2 * (n + diskRegular z r x x) / 2 - c) := by
  simp only [Real.exp_sub]
  exact ⟨(circle_exp_moment hA ha hn hx t).1.div_const _, by
    rw [integral_div, (circle_exp_moment hA ha hn hx t).2]⟩

lemma initialWeight_moment (hA : S31.A1_ExactCovariance)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n δ : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hδ : δ ∈ Icc (0 : ℝ) gapMax)
    {x : ℝ} (hx : x ∈ K) :
    Integrable (fun h => initialWeight b n δ (circle h x n)) (S01.diskLaw z r) ∧
      (∫ h, initialWeight b n δ (circle h x n) ∂S01.diskLaw z r) ≤
        (2 * Real.exp (b + 2 + 4 * r)) * Real.sqrt n := by
  have hn1 : 1 ≤ n := ha.2.2.2.1.trans hn
  have hn0 : 0 ≤ n := by linarith
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hg : diskRegular z r x x ≤ 2 * r := regular_upper ha hx
  have mf : AEStronglyMeasurable (fun h => initialWeight b n δ (circle h x n)) (S01.diskLaw z r) :=
    ((measurable_initialWeight b n δ).comp (measurable_circle x n)).aestronglyMeasurable
  have hpos := fun h : Fld (S01.diskWindow z r) => initialWeight_nonneg (b := b) (n := n) hδ.1 (circle h x n)
  by_cases hsmall : δ * Real.sqrt n ≤ 1
  · let D := 2 * Real.sqrt n * Real.exp ((b + criticalExponent * n) / Real.sqrt n - (criticalExponent - δ) ^ 2 * n / 2)
    have hm := circle_exp_moment hA ha hn hx (criticalExponent - δ - 1 / Real.sqrt n)
    have hi := hm.1.const_mul D
    have hd := fun h : Fld (S01.diskWindow z r) =>
      tilted_weight_envelope (β := circle h x n) hb hn1 hδ hsmall
    have hf : Integrable (fun h => initialWeight b n δ (circle h x n)) (S01.diskLaw z r) :=
      hi.mono' mf (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
        exact hd h)
    refine ⟨hf, (integral_mono hf hi hd).trans ?_⟩
    rw [integral_const_mul, hm.2]
    dsimp [D]
    rw [mul_assoc (2 * Real.sqrt n), ← Real.exp_add]
    have he := Real.exp_le_exp.mpr (small_exponent_bound hb hn1 hδ hsmall
      (by linarith [ha.1] : 0 ≤ 2 * r) hg)
    rw [show b + 2 + 2 * (2 * r) = b + 2 + 4 * r by ring] at he
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * Real.sqrt n)]
  · have hδpos : 0 < δ := by nlinarith [le_of_not_ge hsmall]
    have hcap : 1 / δ ≤ Real.sqrt n := (div_le_iff₀ hδpos).2 (by nlinarith [le_of_not_ge hsmall])
    have hm := circle_exp_shift hA ha hn hx (criticalExponent - δ) ((criticalExponent - δ) ^ 2 * n / 2)
    have hi := hm.1.const_mul (Real.sqrt n)
    have hd : ∀ h : Fld (S01.diskWindow z r), initialWeight b n δ (circle h x n) ≤
        Real.sqrt n * Real.exp ((criticalExponent - δ) * circle h x n - (criticalExponent - δ) ^ 2 * n / 2) := by
      intro h
      exact (mul_le_mul_of_nonneg_left ((weight_saturation hδpos).trans hcap)
        (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hf : Integrable (fun h => initialWeight b n δ (circle h x n)) (S01.diskLaw z r) :=
      hi.mono' mf (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
        exact hd h)
    refine ⟨hf, (integral_mono hf hi hd).trans ?_⟩
    rw [integral_const_mul, hm.2]
    have ht : (criticalExponent - δ) ^ 2 ≤ 4 := by
      have := exponent_lower_bound hδ
      have ha : criticalExponent ≤ 2 := by nlinarith [criticalExponent_sq, criticalExponent_pos]
      nlinarith [hδ.1]
    have htg : (criticalExponent - δ) ^ 2 * diskRegular z r x x ≤ 8 * r :=
      (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right ht ha.1.le])
    have he : Real.exp ((criticalExponent - δ) ^ 2 * (n + diskRegular z r x x) / 2 -
        (criticalExponent - δ) ^ 2 * n / 2) ≤ Real.exp (b + 2 + 4 * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left he hs.le, Real.exp_pos (b + 2 + 4 * r)]

end CriticalFK.P57.Boundary
