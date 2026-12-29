import CriticalFK.P125Split
import CriticalFK.P128Tilt
import CriticalFK.P96Transfer
import CriticalFK.P96Pivot
import CriticalFK.P05CircleNested
import CriticalFK.S06DefsChains

/-! P125. **Removing the endpoint tilt.** The tilt at radius `s` is the tilt at the larger radius `R s`,
independent of the field inside, times a density with bounded moments. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.CircleAvg IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P125
open CriticalFK.S04

section Core
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma cs {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    ∫⁻ ω, f ω * g ω ∂P ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf hg

/-- The exponential as an extended number. -/
def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
lemma ex_rpow (x p : ℝ) : ex x ^ p = ex (p * x) := by
  unfold ex; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
lemma ex_zero : ex 0 = 1 := by simp [ex]
lemma ex_ne_top (x : ℝ) : ex x ≠ ⊤ := ENNReal.ofReal_ne_top
lemma ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
lemma ex_aem {X : Ω → ℝ} (hX : AEMeasurable X P) : AEMeasurable (fun ω => ex (X ω)) P :=
  (Real.measurable_exp.comp_aemeasurable hX).ennreal_ofReal

/-- The outer part `A` of the exponent is independent of the inner part `b` and of `Φ`. -/
theorem tilt_core {A b : Ω → ℝ} {Φ : Ω → ℝ≥0∞} (hA : AEMeasurable A P) (hb : AEMeasurable b P)
    (hΦ : AEMeasurable Φ P) (hi : IndepFun A (fun ω => (b ω, Φ ω)) P) {l c : ℝ}
    (h1 : ∫⁻ ω, ex (l * (A ω + b ω) - c) ∂P = 1) (h2 : 1 ≤ ∫⁻ ω, ex (l * b ω) ∂P) :
    ∫⁻ ω, ex (l * (A ω + b ω) - c) * Φ ω ∂P ≤
      (∫⁻ ω, ex (2 * (l * b ω)) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, Φ ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  have he : ∀ ω, ex (l * (A ω + b ω) - c) = ex (-c) * (ex (l * A ω) * ex (l * b ω)) := fun ω => by
    rw [← ex_add, ← ex_add]; congr 1; ring
  have mA : AEMeasurable (fun ω => ex (l * A ω)) P := ex_aem (hA.const_mul l)
  have mb : AEMeasurable (fun ω => ex (l * b ω)) P := ex_aem (hb.const_mul l)
  have me : Measurable ex := Real.measurable_exp.ennreal_ofReal
  have i1 : IndepFun (fun ω => ex (l * A ω)) (fun ω => ex (l * b ω)) P :=
    hi.comp (me.comp (measurable_id.const_mul l)) (me.comp (measurable_fst.const_mul l))
  have i2 : IndepFun (fun ω => ex (l * A ω)) (fun ω => ex (l * b ω) * Φ ω) P :=
    hi.comp (me.comp (measurable_id.const_mul l)) ((me.comp (measurable_fst.const_mul l)).mul measurable_snd)
  have e1 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' mA mb i1
  have e2 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' mA (mb.mul hΦ) i2
  simp only [Pi.mul_apply] at e1 e2
  simp only [he] at h1 ⊢
  rw [lintegral_const_mul' _ _ (ex_ne_top _), e1] at h1
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ (ex_ne_top _), e2]
  have h3 : ex (-c) * ∫⁻ ω, ex (l * A ω) ∂P ≤ 1 := by
    rw [← h1, ← mul_assoc]; exact le_mul_of_one_le_right zero_le h2
  rw [← mul_assoc]
  refine (mul_le_mul' h3 (cs mb hΦ)).trans ?_
  rw [one_mul]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  congr 1
  exact lintegral_congr fun ω => ex_rpow _ _
end Core

/-- The increments of the circle averages. -/
def inc (r : ℝ) (z : ℂ) (s : ℝ) (w : ℂ) (h : PlaneField) : ℝ := circleAvg h r z - circleAvg h s w

lemma inc_measurable (r : ℝ) (z : ℂ) (s : ℝ) (w : ℂ) : Measurable (inc r z s w) :=
  (measurable_circleAvg_left r z).sub (measurable_circleAvg_left s w)

lemma inc_moment {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) (c : ℝ) :
    ∫⁻ h, ex (c * inc r z s w h) ∂wp = ex (Var[inc r z s w; wp] * c ^ 2 / 2) := by
  obtain ⟨h1, h2⟩ := map_cInc (h := id) wp_norm.1 hr hs z w
  have h0 : 0 ≤ Var[inc r z s w; wp] := variance_nonneg _ _
  have h2' : Var[inc r z s w; wp] = incCov z r w s z r w s := h2
  have := P96.lintegral_exp_gauss (P := wp) (inc_measurable r z s w).aemeasurable h1 c
  rw [ex, ← h2', Real.coe_toNNReal _ h0] at *
  exact this

lemma var_same {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (z : ℂ) : Var[inc r z s z; wp] = Real.log (s / r) := by
  have hs := hr.trans_le hrs
  have h2 : Var[inc r z s z; wp] = incCov z r z s z r z s := (map_cInc (h := id) wp_norm.1 hr hs z z).2
  rw [h2]
  unfold incCov
  rw [P05.circCov_nested hr hr (by simp), circCov_comm hs hr, P05.circCov_nested hr hs (by simpa),
    P05.circCov_nested hs hs (by simp), Real.log_div hs.ne' hr.ne']
  ring

lemma inc_mean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) : ∫ h, inc r z s w h ∂wp = 0 := by
  obtain ⟨h1, -⟩ := map_cInc (h := id) wp_norm.1 hr hs z w
  have h1' : wp.map (inc r z s w) = gaussianReal 0 (incCov z r w s z r w s).toNNReal := h1
  have h := integral_map (μ := wp) (f := fun y : ℝ => y) (inc_measurable r z s w).aemeasurable
    measurable_id.aestronglyMeasurable
  rw [← h, h1']
  exact integral_id_gaussianReal

lemma semi_ae (t x : ℝ) : ∀ᵐ h ∂wp, semicircleAverage (P96.T4 h) t x = √2 * inc (Real.exp (-t)) x 4 0 h := by
  filter_upwards [P40.ae_planeCircleGood] with h hh
  exact P96.semicircle_T4 hh t x

lemma average_var (t x : ℝ) : averageVariance t x = 2 * Var[inc (Real.exp (-t)) x 4 0; wp] := by
  unfold averageVariance
  rw [P96.pinnedLaw_eq, integral_map P96.measurable_T4.aemeasurable
    ((P96.measurable_semicircle t x).pow_const 2).aestronglyMeasurable,
    variance_of_integral_eq_zero (inc_measurable _ _ _ _).aemeasurable (inc_mean (Real.exp_pos _) (by norm_num) _ _),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [semi_ae t x] with h hh
  simp only [hh, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem tilt_bound {B R : ℝ} (hB : 0 < B) (hR : 1 ≤ R) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, ∀ x ∈ enlargedInterval,
    ∀ l : ℝ, |l| ≤ B → ∀ Ψ : PlaneField → ℝ≥0∞, AEMeasurable Ψ pinnedLaw → ∀ Φ : PlaneField → ℝ≥0∞, AEMeasurable Φ wp →
      (∀ᵐ h ∂wp, Ψ (P96.T4 h) ≤ Φ h) →
      (R * S06.scale n ≤ 3 → IndepFun (inc (R * S06.scale n) x 4 0)
        (fun h => (inc (S06.scale n) x (R * S06.scale n) x h, Φ h)) wp) →
      ∫⁻ h, Ψ h ∂gaussianTilt l ((n : ℝ) + 4) x ≤ C * (∫⁻ h, Φ h ^ (2 : ℝ) ∂wp) ^ (1 / 2 : ℝ) := by
  refine ⟨ex (B ^ 2 * (2 * Real.log R + 2)), ex_ne_top _, fun n x hx l hl Ψ hΨ Φ hΦ hle hi => ?_⟩
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hl2 : l ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  set s := S06.scale n
  have hs : 0 < s := Real.exp_pos _
  have hRs : 0 < R * s := by positivity
  set v := Var[inc s x 4 0; wp]
  have hv : averageVariance ((n : ℝ) + 4) x = 2 * v := average_var _ x
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have h22 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e0 : ∫⁻ h, Ψ h ∂gaussianTilt l ((n : ℝ) + 4) x ≤ ∫⁻ h, ex (l * √2 * inc s x 4 0 h - l ^ 2 * v) * Φ h ∂wp := by
    unfold gaussianTilt
    have mD : Measurable fun h : PlaneField => ENNReal.ofReal (Real.exp (l * semicircleAverage h ((n : ℝ) + 4) x -
        l ^ 2 * averageVariance ((n : ℝ) + 4) x / 2)) :=
      (((P96.measurable_semicircle _ x).const_mul l).sub_const _).exp.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul₀ mD.aemeasurable hΨ, P96.pinnedLaw_eq,
      lintegral_map' (by rw [← P96.pinnedLaw_eq]; exact mD.aemeasurable.mul hΨ) P96.measurable_T4.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hle, semi_ae ((n : ℝ) + 4) x] with h h1 h2
    simp only [Pi.mul_apply]
    refine mul_le_mul' (le_of_eq ?_) h1
    rw [h2, hv]
    show ex _ = ex _
    congr 1
    show l * (√2 * inc s x 4 0 h) - l ^ 2 * (2 * v) / 2 = _
    ring
  refine e0.trans ?_
  have m4 : ∀ c : ℝ, ∫⁻ h, ex (c * inc s x 4 0 h) ∂wp = ex (v * c ^ 2 / 2) := fun c => inc_moment hs (by norm_num) _ _ c
  have esub : ∀ (c d : ℝ) (h : PlaneField), ex (c * inc s x 4 0 h - d) = ex (-d) * ex (c * inc s x 4 0 h) := fun c d h => by
    rw [← ex_add]; congr 1; ring
  rcases le_or_gt (R * s) 3 with h3 | h3
  · -- the outer average is independent of the inner field
    have hsR : s ≤ R * s := le_mul_of_one_le_left hs.le hR
    have mb : ∀ c : ℝ, ∫⁻ h, ex (c * inc s x (R * s) x h) ∂wp = ex (Real.log R * c ^ 2 / 2) := fun c => by
      rw [inc_moment hs hRs, var_same hs hsR, mul_div_cancel_right₀ _ hs.ne']
    have hsum : ∀ h, inc s x 4 0 h = inc (R * s) x 4 0 h + inc s x (R * s) x h := fun h => by unfold inc; ring
    simp only [hsum]
    refine (tilt_core (inc_measurable _ _ _ _).aemeasurable (inc_measurable _ _ _ _).aemeasurable hΦ (hi h3) ?_ ?_).trans ?_
    · simp only [← hsum, esub]
      rw [lintegral_const_mul' _ _ (ex_ne_top _), m4, ← ex_add, ← ex_zero]
      congr 1; rw [mul_pow, h22]; ring
    · rw [mb, ← ex_zero]; exact ex_mono (by positivity)
    · refine mul_le_mul' ?_ le_rfl
      simp only [← mul_assoc]
      rw [mb, ex_rpow]
      refine ex_mono ?_
      have : 1 / 2 * (Real.log R * (2 * l * √2) ^ 2 / 2) = l ^ 2 * (2 * Real.log R) := by rw [mul_pow, h22]; ring
      rw [this]
      exact mul_le_mul hl2 (by linarith) (by positivity) (by positivity)
  · refine (cs (ex_aem (((inc_measurable _ _ _ _).const_mul _).sub_const _).aemeasurable) hΦ).trans (mul_le_mul' ?_ le_rfl)
    simp only [ex_rpow]
    have e1 : ∀ h, ex (2 * (l * √2 * inc s x 4 0 h - l ^ 2 * v)) = ex (-(2 * (l ^ 2 * v))) * ex (2 * (l * √2) * inc s x 4 0 h) :=
      fun h => by rw [← ex_add]; congr 1; ring
    simp only [e1]
    rw [lintegral_const_mul' _ _ (ex_ne_top _), m4, ← ex_add, ex_rpow]
    refine ex_mono ?_
    have h4 : v = (n : ℝ) + 4 + Real.log 4 := by
      have := P128.variance_eq (n + 4) hx
      push_cast at this
      rw [hv] at this; linarith
    have h5 : (n : ℝ) + 4 ≤ Real.log R := by
      have h6 : 1 ≤ R * Real.exp (-((n : ℝ) + 4)) := by have : (3 : ℝ) < R * Real.exp (-((n : ℝ) + 4)) := h3; linarith
      rw [Real.le_log_iff_exp_le (by linarith)]
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos ((n : ℝ) + 4)).le
      rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h7
    have h8 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have h9 : 1 / 2 * (-(2 * (l ^ 2 * v)) + v * (2 * (l * √2)) ^ 2 / 2) = l ^ 2 * v := by
      have : (2 * (l * √2)) ^ 2 = 8 * l ^ 2 := by rw [mul_pow, mul_pow, h22]; ring
      rw [this]; ring
    rw [h9]
    exact mul_le_mul hl2 (by linarith) hv0 (by positivity)

end CriticalFK.P125
