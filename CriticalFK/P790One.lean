import CriticalFK.P790Mode

/-! Total variation for one folded mode: joint law of the past on `[0,1]` and the
path after `u`, against independent past and stationary path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P790
open MoT CriticalFK.P605 MoT.S03F3 MoT.S03F5 MoT.S06P6

/-- The path from its value at the section and the innovation after it. -/
def glue (n : ℕ) (y : ℝ × MoT.HalfPath) : MoT.HalfPath :=
  ⟨fun t => (√2)⁻¹ * (Real.exp (-(n * (t : ℝ))) * y.1 + y.2 t), by fun_prop⟩
theorem measurable_glue (n : ℕ) : Measurable (glue n) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ((measurable_fst.const_mul _).add ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _

def one1 : Icc (0 : ℝ) 1 := ⟨1, by simp⟩

theorem sqrt_cancel (x : ℝ) : (√2)⁻¹ * (√2 * x) = x := by
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem tl_glue (n : ℕ) {u : ℝ} {v : ℝ≥0} (huv : (v : ℝ) = u - 1) (b : C(ℝ, ℝ)) :
    tl u b = glue n (cutMode n (√2 * pst b one1) v (inn n b)) := by
  ext t
  show b (u + t) = (√2)⁻¹ * (Real.exp (-(n * (t : ℝ))) * (√2 * b 1 * Real.exp (-(n * (v : ℝ))) + inn n b v) +
    (inn n b (v + t) - Real.exp (-(n * (t : ℝ))) * inn n b v))
  rw [inn_apply n b (v + t), NNReal.coe_add,
    show -((n : ℝ) * ((v : ℝ) + t)) = -(n * (t : ℝ)) + -(n * (v : ℝ)) by ring, Real.exp_add]
  rw [show (1 : ℝ) + ((v : ℝ) + t) = u + t by rw [huv]; ring]
  conv_lhs => rw [← sqrt_cancel (b (u + t))]
  ring

theorem tl_stat (n : ℕ) (a : C(ℝ, ℝ)) : tl 0 a = glue n (statMode n 0 (dil a)) := by
  ext t
  show a (0 + t) = (√2)⁻¹ * (Real.exp (-(n * (t : ℝ))) * (√2 * a 0) +
    (√2 * a (t + 0) - Real.exp (-(n * (t : ℝ))) * (√2 * a (0 + 0))))
  rw [zero_add, add_zero, add_zero]
  conv_lhs => rw [← sqrt_cancel (a t)]
  ring

/-- The law of the past of one folded mode. -/
def pastL (n : ℕ) : Measure Past1 := ((S03F3.modeLaw 1 n).map foldMode).map pst
/-- The joint law of the past and the path after `u`. -/
def jointL (n : ℕ) (u : ℝ) : Measure (Past1 × MoT.HalfPath) :=
  (S03F3.modeLaw 1 n).map fun a => (pst (foldMode a), tl u (foldMode a))
/-- The law of the stationary half-path. -/
def statL (n : ℕ) : Measure MoT.HalfPath := (S03F3.modeLaw 1 n).map (tl 0)

theorem prob_mode {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (S03F3.modeLaw 1 n) :=
  (gpath_mode zero_le_one hn).prob

theorem jointL_apply {n : ℕ} (hn : 0 < n) {u : ℝ} {v : ℝ≥0} (huv : (v : ℝ) = u - 1)
    {B : Set (Past1 × MoT.HalfPath)} (hB : MeasurableSet B) :
    jointL n u B = ∫⁻ P, (mixMode n).map (cutMode n (√2 * P one1) v)
      {y | (P, glue n y) ∈ B} ∂pastL n := by
  have : IsProbabilityMeasure (mixMode n) := (mode_spec hn).1
  have m1 : Measurable fun q : Past1 × MoT.HalfPath => cutMode n (√2 * q.1 one1) v q.2 := by
    have h1 : Measurable fun q : Past1 × MoT.HalfPath => q.1 one1 :=
      (ContinuousMap.measurable_eval one1).comp measurable_fst
    have h2 : ∀ t : ℝ≥0, Measurable fun q : Past1 × MoT.HalfPath => q.2 t := fun t =>
      (ContinuousMap.measurable_eval t).comp measurable_snd
    exact (((h1.const_mul _).mul_const _).add (h2 v)).prodMk
      (ContinuousMap.measurable_iff_eval.2 fun t => (h2 (v + t)).sub ((h2 v).const_mul _))
  have mG : Measurable fun q : Past1 × MoT.HalfPath => (q.1, glue n (cutMode n (√2 * q.1 one1) v q.2)) :=
    measurable_fst.prodMk ((measurable_glue n).comp m1)
  have e : jointL n u = ((pastL n).prod (mixMode n)).map
      fun q => (q.1, glue n (cutMode n (√2 * q.1 one1) v q.2)) := by
    unfold jointL pastL
    rw [← past_inn hn, Measure.map_map mG (measurable_pst.prodMk (measurable_inn n)),
      Measure.map_map (mG.comp (measurable_pst.prodMk (measurable_inn n))) measurable_foldMode]
    congr 1
    funext a
    exact Prod.ext rfl (tl_glue n huv (foldMode a))
  rw [e, Measure.map_apply mG hB, Measure.prod_apply (mG hB)]
  refine lintegral_congr fun P => ?_
  have hs : MeasurableSet {y : ℝ × MoT.HalfPath | (P, glue n y) ∈ B} :=
    (measurable_const.prodMk (measurable_glue n)) hB
  rw [Measure.map_apply (measurable_cut1 n _ v) hs]
  rfl

theorem statL_eq {n : ℕ} (hn : 0 < n) :
    statL n = ((gaussianReal 0 (2 / n : ℝ).toNNReal).prod (mixMode n)).map (glue n) := by
  rw [← map_statMode hn 0, ← map_dil hn, Measure.map_map (measurable_glue n) (measurable_statMode n 0),
    Measure.map_map ((measurable_glue n).comp (measurable_statMode n 0)) measurable_dil]
  unfold statL
  congr 1
  funext a
  exact tl_stat n a

/-- The second moment of the value at the cut. -/
theorem past_moment {n : ℕ} (hn : 0 < n) :
    ∫⁻ P, ENNReal.ofReal ((P one1) ^ 2) ∂pastL n ≤ ENNReal.ofReal 2 := by
  have H := gpath_fold hn
  have := H.prob
  unfold pastL
  rw [lintegral_map (((ContinuousMap.measurable_eval one1).pow_const 2).ennreal_ofReal) measurable_pst]
  show ∫⁻ b : C(ℝ, ℝ), ENNReal.ofReal ((b 1) ^ 2) ∂_ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (H.memLp 1).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := variance_of_integral_eq_zero (measurable_coord 1).aemeasurable (H.mean 1)
  rw [← h, ← covariance_self (measurable_coord 1).aemeasurable, H.cov]
  unfold covF
  have h3 : ∀ x : ℝ, Real.exp (-(n * |x|)) ≤ 1 := fun x => by
    rw [Real.exp_le_one_iff]; have : (0 : ℝ) ≤ n * |x| := by positivity
    linarith
  calc _ ≤ 1 * ((1 : ℝ) + 1) := by gcongr; exacts [inv_le hn, h3 _, h3 _]
    _ = 2 := by norm_num

/-- **One mode.** -/
theorem one_mode {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 2 ≤ u) {B : Set (Past1 × MoT.HalfPath)}
    (hB : MeasurableSet B) : (pastL n).prod (statL n) B ≤ jointL n u B +
      ENNReal.ofReal (3 * (n * |(5 : ℝ)| * Real.exp (-(n * (u - 1)))) + Real.exp (-(2 * n * (u - 1)))) := by
  have : IsProbabilityMeasure (mixMode n) := (mode_spec hn).1
  have := prob_mode hn
  have : IsProbabilityMeasure (pastL n) := by unfold pastL; infer_instance
  have : IsProbabilityMeasure (statL n) := by unfold statL; infer_instance
  let v : ℝ≥0 := ⟨u - 1, by linarith⟩
  have huv : (v : ℝ) = u - 1 := rfl
  have hv : 1 ≤ v := by rw [← NNReal.coe_le_coe, huv]; push_cast; linarith
  set E := Real.exp (-(n * (u - 1))) with hE
  set E' := Real.exp (-(2 * n * (u - 1))) with hE'
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE0' : 0 ≤ E' := (Real.exp_pos _).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have msq : Measurable fun P : Past1 => ENNReal.ofReal ((P one1) ^ 2) :=
    ((ContinuousMap.measurable_eval one1).pow_const 2).ennreal_ofReal
  have msec : ∀ P : Past1, MeasurableSet {y : ℝ × MoT.HalfPath | (P, glue n y) ∈ B} := fun P =>
    (measurable_const.prodMk (measurable_glue n)) hB
  have step : ∀ P : Past1, statL n (Prod.mk P ⁻¹' B) ≤
      (mixMode n).map (cutMode n (√2 * P one1) v) {y | (P, glue n y) ∈ B} +
        (ENNReal.ofReal (3 * n * E + E') + ENNReal.ofReal (6 * n * E) * ENNReal.ofReal ((P one1) ^ 2)) := by
    intro P
    rw [statL_eq hn, Measure.map_apply (measurable_glue n) (measurable_prodMk_left hB)]
    refine (tv_one hn (√2 * P one1) hv (msec P)).trans ?_
    rw [huv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h1 : |√2 * P one1| ≤ 1 + 2 * (P one1) ^ 2 := by
      have h2 : |√2 * P one1| ^ 2 = 2 * (P one1) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_nonneg (|√2 * P one1| - 1), abs_nonneg (√2 * P one1)]
    have h3 : (n : ℝ) * |√2 * P one1| * E ≤ n * (1 + 2 * (P one1) ^ 2) * E := by gcongr
    calc _ ≤ 3 * (n * (1 + 2 * (P one1) ^ 2) * E) + E' := by linarith
      _ = _ := by ring
  rw [Measure.prod_apply hB, jointL_apply hn huv hB]
  refine (lintegral_mono step).trans ?_
  have mr : Measurable fun P : Past1 => ENNReal.ofReal (3 * n * E + E') +
      ENNReal.ofReal (6 * n * E) * ENNReal.ofReal ((P one1) ^ 2) := measurable_const.add (msq.const_mul _)
  rw [lintegral_add_right _ mr,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ msq]
  gcongr
  calc _ ≤ ENNReal.ofReal (3 * n * E + E') + ENNReal.ofReal (6 * n * E) * ENNReal.ofReal 2 := by
        gcongr; exact past_moment hn
    _ = ENNReal.ofReal (3 * (n * |(5 : ℝ)| * E) + E') := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        congr 1; ring

end CriticalFK.P790
