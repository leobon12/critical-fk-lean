import CriticalFK.P162ReferenceBins
import CriticalFK.P162Clock

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

def coord (s : Bool) (x : ℝ × ℝ) : ℝ := if s then x.1 else x.2
lemma measurable_coord (s : Bool) : Measurable (coord s) := by
  cases s; exact measurable_snd; exact measurable_fst
lemma coord_trunc (s : Bool) (R : ℝ) (x : ℝ × ℝ) :
    coord s (pairTrunc R x) = truncatedReal R (coord s x) := by cases s <;> rfl
lemma coord_value (s : Bool) (a : ℝ) (N : ℕ) (x : ℝ × ℝ) :
    coord s (pairValue a (pairLabel a N x)) = binValue a (binLabel a N (coord s x)) := by cases s <;> rfl

lemma cap_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (a : ℝ) : Integrable (fun x => cappedSquare a (f x)) μ :=
  Integrable.of_bound ((measurable_cappedSquare a).comp hf).aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (cappedSquare_nonneg _ _)]; exact cappedSquare_le_one _ _)

lemma quantized_variance_bound (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (N : ℕ) (s : Bool) :
    (∫ x, (coord s (pairTrunc (a * (N + 1)) x) - coord s (pairValue a (pairLabel a N x))) ^ 2 ∂μ) ≤
      a ^ 2 * ∫ x, cappedSquare a (coord s x) ∂μ := by
  simp only [coord_trunc, coord_value]
  have hm := ((measurable_truncatedReal (a * (N + 1))).comp (measurable_coord s)).sub
    ((measurable_of_countable (binValue a)).comp ((measurable_binLabel ha N).comp (measurable_coord s)))
  have hi : Integrable (fun x => (truncatedReal (a * (N + 1)) (coord s x) -
      binValue a (binLabel a N (coord s x))) ^ 2) μ := by
    apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (a ^ 2)
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (bin_residual_sq ha N _).trans (mul_le_of_le_one_right (sq_nonneg a) (cappedSquare_le_one _ _))
  rw [← integral_const_mul]
  exact integral_mono hi ((cap_integrable μ (measurable_coord s) a).const_mul _)
    (fun x => bin_residual_sq ha N (coord s x))

lemma cappedSquare_large {a x : ℝ} (ha : 0 < a) (hx : a < |x|) : cappedSquare a x = 1 := by
  unfold cappedSquare
  apply min_eq_right
  rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos ha, one_le_div ha]
  exact hx.le

lemma truncation_tail_bound (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 < R) : μ.real {x | pairTrunc R x ≠ x} ≤
      (∫ x, cappedSquare R x.1 ∂μ) + ∫ x, cappedSquare R x.2 ∂μ := by
  let B := {x | pairTrunc R x ≠ x}
  have hB : MeasurableSet B := (measurableSet_eq_fun (measurable_pairTrunc R) measurable_id).compl
  rw [← integral_indicator_one hB, ← integral_add
    (cap_integrable μ measurable_fst R) (cap_integrable μ measurable_snd R)]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hB)
    ((cap_integrable μ measurable_fst R).add (cap_integrable μ measurable_snd R))
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    simp only [Pi.one_apply, Pi.add_apply]
    have H : R < |x.1| ∨ R < |x.2| := by
      by_contra H
      simp only [not_or, not_lt] at H
      apply hx
      exact Prod.ext (by simp [pairTrunc, truncatedReal, H.1]) (by simp [pairTrunc, truncatedReal, H.2])
    rcases H with H | H
    · rw [cappedSquare_large hR H]; linarith [cappedSquare_nonneg R x.2]
    · rw [cappedSquare_large hR H]; linarith [cappedSquare_nonneg R x.1]
  · rw [indicator_of_notMem hx]
    exact add_nonneg (cappedSquare_nonneg _ _) (cappedSquare_nonneg _ _)

lemma cauchy_coord_integral (h : ℝ≥0) (s : Bool) (f : ℝ → ℝ) :
    (∫ x, f (coord s x) ∂cauchyStepLaw h) = ∫ x, f x ∂cauchyMeasure 0 (F04.cauchyTimeScale h) := by
  cases s <;> simp only [coord, Bool.false_eq_true, ↓reduceIte, cauchyStepLaw,
    integral_fun_fst, integral_fun_snd, probReal_univ, one_smul]

lemma cauchy_coord_cap {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 < a) (s : Bool) :
    (∫ x, cappedSquare a (coord s x) ∂cauchyStepLaw h) ≤ 8 * h / a := by
  rw [cauchy_coord_integral]
  simpa only [Real.coe_toNNReal _ ha.le] using cauchy_cap_bound hh (Real.toNNReal_pos.mpr ha)

lemma cauchy_coord_truncated_mean {h : ℝ≥0} (hh : 0 < h) (R : ℝ) (s : Bool) :
    (∫ x, coord s (pairTrunc R x) ∂cauchyStepLaw h) = 0 := by
  simp only [coord_trunc, cauchy_coord_integral]
  exact cauchy_truncated_mean hh R

lemma reference_cap_compare {q : ℤ → ℝ} (hq : P33.LogTail q) {P a : ℝ}
    (ha : 0 < a) (s : Bool) :
    (∫ x, cappedSquare a (coord s x) ∂qStepLaw q P) ≤ ∫ x, P33.cap (a * P) x ∂P33.moveLaw q := by
  let _ := hq.isProbabilityMeasure_move
  have hm : Measurable (fun x : ℝ × ℝ => cappedSquare a (coord s x)) :=
    (measurable_cappedSquare a).comp (measurable_coord s)
  rw [qStepLaw, integral_map (measurable_scaledMove P).aemeasurable hm.aestronglyMeasurable]
  apply integral_mono
    (cap_integrable _ ((measurable_coord s).comp (measurable_scaledMove P)) a)
    (P33.integrable_cap hq _)
  rintro ⟨side,d⟩
  cases s <;> cases side <;> simp [coord, scaledMove, S08.rawVector, cappedSquare, P33.cap,
    div_div, mul_comm, le_min (sq_nonneg _) zero_le_one]

lemma reference_cap_bound {q : ℤ → ℝ} (hq : P33.LogTail q) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ P : ℝ in atTop, ∀ s : Bool,
      (∫ x, cappedSquare a (coord s x) ∂qStepLaw q P) / mesh P ≤ (80 * Real.pi ^ 2) / a := by
  obtain ⟨P₀,H⟩ := hq.integral_cap_le
  have hlim := tendsto_id.const_mul_atTop ha
  have hlog := (log_mul_ratio ha).eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hlim.eventually_ge_atTop P₀, hlim.eventually_gt_atTop 1,
    eventually_gt_atTop (1 : ℝ), hlog] with P hP0 haP hP hl s
  rw [div_mesh hP]
  have H1 := (reference_cap_compare hq ha s).trans (H (a * P) hP0 haP)
  have H2 := mul_le_mul_of_nonneg_left H1 (P33.peelingTime_pos hP).le
  have he : F05.peelingTime P * (80 * (Real.log (a * P) / (a * P))) =
      (40 * Real.pi ^ 2 / a) * (Real.log (a * P) / Real.log P) := by
    unfold F05.peelingTime; field_simp; ring
  rw [he] at H2
  exact H2.trans ((mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 40 * Real.pi ^ 2 / a by positivity)).trans_eq (by ring))

lemma reference_trunc_integral {q : ℤ → ℝ} {P R : ℝ} (hP : 0 < P) (s : Bool) :
    (∫ x, coord s (pairTrunc R x) ∂qStepLaw q P) =
      (∫ x, P33.trunc (R * P) (if s then .left else .right) x ∂P33.moveLaw q) / P := by
  have hm : Measurable (fun x : ℝ × ℝ => coord s (pairTrunc R x)) :=
    (measurable_coord s).comp (measurable_pairTrunc R)
  rw [qStepLaw, integral_map (measurable_scaledMove P).aemeasurable hm.aestronglyMeasurable, ← integral_div]
  apply integral_congr_ae
  refine .of_forall ?_
  rintro ⟨side,d⟩
  have he : |(d : ℝ) / P| ≤ R ↔ |(d : ℝ)| ≤ R * P := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
  cases s <;> cases side <;> simp [coord, pairTrunc, truncatedReal, scaledMove, S08.rawVector, P33.trunc, he, ite_div]

lemma reference_trunc_mean_limit {q : ℤ → ℝ} (hq : P33.LogTail q) {R : ℝ} (hR : 0 < R)
    (s : Bool) : Tendsto (fun P : ℝ =>
      |∫ x, coord s (pairTrunc R x) ∂qStepLaw q P| / mesh P) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := hq.trunc_mean
  apply squeeze_zero' (Eventually.of_forall fun P => by positivity)
    (g := fun P => F05.peelingTime P / P * C)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    have hp := zero_lt_one.trans hP
    rw [reference_trunc_integral hp, abs_div, abs_of_pos hp, div_mesh hP]
    have H' := mul_le_mul_of_nonneg_left (H (R * P) (mul_pos hR hp) (if s then .left else .right))
      (div_nonneg (P33.peelingTime_pos hP).le hp.le)
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using H'
  · simpa using clock_div_scale.mul_const C

end CriticalFK.P162
