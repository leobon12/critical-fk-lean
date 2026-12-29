import CriticalFK.P34LogAbel
import CriticalFK.P34Cauchy
import CriticalFK.P34Tail
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Page 77, the premise of the survival estimate for the walks of (5.1): the probability of
a nonnegative endpoint tends to one half, by attraction to the symmetric Cauchy law. -/

noncomputable section
open Set Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open Real (log cos sin)
open scoped NNReal ENNReal
namespace CriticalFK.P34

lemma summable_pmf (p : PMF ℤ) : Summable fun d => (p d).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

lemma sum_pmf (p : PMF ℤ) : ∑' d, (p d).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun d => p.apply_ne_top d, p.tsum_coe]; rfl

/-- The characteristic function as a series over the natural numbers. -/
lemma charFun_series (p : PMF ℤ) (v : ℝ) :
    HasSum (fun j : ℕ => ((p (j : ℤ)).toReal + (p (-(j : ℤ))).toReal) * (1 - cos (j * v)))
        (1 - (charFun (P185.realLaw p) v).re) ∧
      HasSum (fun j : ℕ => ((p (j : ℤ)).toReal - (p (-(j : ℤ))).toReal) * sin (j * v))
        (charFun (P185.realLaw p) v).im := by
  have hq := summable_pmf p
  let f : ℤ → ℂ := fun d => Complex.exp ((v : ℂ) * ((d : ℝ) : ℂ) * Complex.I)
  have hfn (d : ℤ) : ‖f d‖ = 1 := by
    simp only [f]; rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  have hint : Integrable f p.toMeasure :=
    Integrable.of_bound (C := 1) (measurable_of_countable f).aestronglyMeasurable
      (ae_of_all _ fun d => (hfn d).le)
  have h1 : charFun (P185.realLaw p) v = ∑' d, (p d).toReal • f d := by
    rw [← PMF.integral_eq_tsum p f hint, charFun_apply_real, P185.realLaw,
      integral_map P185.measurable_castZ.aemeasurable (by fun_prop)]
  have hs : Summable fun d => (p d).toReal • f d := by
    refine Summable.of_norm_bounded hq fun d => ?_
    rw [norm_smul, hfn, mul_one, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hH := hs.hasSum
  rw [← h1] at hH
  have hre := Complex.reCLM.hasSum hH
  have him := Complex.imCLM.hasSum hH
  have ere (d : ℤ) : Complex.reCLM ((p d).toReal • f d) = (p d).toReal * cos (d * v) := by
    simp only [f, Complex.reCLM_apply, Complex.smul_re, smul_eq_mul]
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm v]
  have eim (d : ℤ) : Complex.imCLM ((p d).toReal • f d) = (p d).toReal * sin (d * v) := by
    simp only [f, Complex.imCLM_apply, Complex.smul_im, smul_eq_mul]
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_comm v]
  have h1' : HasSum (fun d : ℤ => (p d).toReal * (1 - cos (d * v)))
      (1 - (charFun (P185.realLaw p) v).re) := by
    have h2 := hq.hasSum
    rw [sum_pmf] at h2
    refine (h2.sub hre).congr_fun fun d => ?_
    rw [ere]; ring
  have h2' : HasSum (fun d : ℤ => (p d).toReal * sin (d * v))
      (charFun (P185.realLaw p) v).im := him.congr_fun fun d => (eim d).symm
  constructor
  · have h3 := h1'.nat_add_neg
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, sub_self, mul_zero, add_zero] at h3
    refine h3.congr_fun fun j => ?_
    push_cast
    rw [neg_mul, Real.cos_neg]; ring
  · have h3 := h2'.nat_add_neg
    simp only [Int.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero] at h3
    refine h3.congr_fun fun j => ?_
    push_cast
    rw [neg_mul, Real.sin_neg]; ring

/-- The symmetric truncated mean. -/
lemma trunc_mean (q : ℤ → ℝ) (K : ℕ) :
    ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * q d =
      ∑ j ∈ Finset.range (K + 1), (j : ℝ) * (q (j : ℤ) - q (-(j : ℤ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have e : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ)
          (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by
        simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega)]
    push_cast; ring

section
variable {p : PMF ℤ} {c : ℝ}
  (hpos : Tendsto (fun j : ℕ => (p (j : ℤ)).toReal / (Real.log j / (j : ℝ) ^ 2)) atTop (𝓝 c))
  (hneg : Tendsto (fun j : ℕ => (p (-(j : ℤ))).toReal / (Real.log j / (j : ℝ) ^ 2)) atTop (𝓝 c))
  (hmean : ∃ C : ℝ, ∀ K : ℕ,
    |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal| ≤ C)

lemma lw_ne : ∀ᶠ j : ℕ in atTop, lw j ≠ 0 := by
  filter_upwards [eventually_ge_atTop 2] with j hj
  have h : (1 : ℝ) < j := by exact_mod_cast hj
  exact (div_pos (Real.log_pos h) (by positivity)).ne'

include hpos hneg in
/-- The real part. -/
lemma re_asymp : Tendsto (fun v => (1 - (charFun (P185.realLaw p) v).re) / lV v) (𝓝[>] 0)
    (𝓝 (c * Real.pi)) := by
  let r : ℕ → ℝ := fun j => (p (j : ℤ)).toReal + (p (-(j : ℤ))).toReal - 2 * c * lw j
  have hr : r =o[atTop] lw := by
    refine (isLittleO_iff_tendsto' (lw_ne.mono fun j h h' => absurd h' h)).2 ?_
    have h1 := (hpos.add hneg).sub_const (2 * c)
    rw [show c + c - 2 * c = 0 by ring] at h1
    refine h1.congr' (lw_ne.mono fun j h => ?_)
    simp only [r]
    rw [sub_div, add_div, mul_div_assoc (2 * c), div_self h, mul_one]; rfl
  obtain ⟨h1, h2⟩ := cos_kernel hr
  have h3 := h2.tendsto_div_nhds_zero
  have h4 := cos_ratio.const_mul (2 * c)
  rw [show 2 * c * (Real.pi / 2) = c * Real.pi by ring] at h4
  have h5 : Tendsto (fun v => (∑' j : ℕ, r j * (1 - cos (j * v))) / lV v) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h1, small_ev] with v hv hs
    have hV : 0 < lV v := mul_pos hs.1 (by linarith [hs.2.2])
    rw [norm_div, Real.norm_of_nonneg hV.le]
    gcongr
    refine tsum_of_norm_bounded hv.hasSum fun j => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by
      have := Real.cos_le_one (j * v); linarith)]
  have h6 := h4.add h5
  rw [add_zero] at h6
  refine h6.congr' ?_
  filter_upwards [h1, small_ev] with v hv hs
  have a1 := (cos_weight hs.1 hs.2.1).1.hasSum.mul_left (2 * c)
  have a2 : Summable fun j : ℕ => r j * (1 - cos (j * v)) :=
    Summable.of_norm_bounded hv fun j => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by
        have := Real.cos_le_one (j * v); linarith)]
  have a3 := (a1.add a2.hasSum).unique ((charFun_series p v).1.congr_fun fun j => by
    simp only [r]; ring)
  rw [← a3]; ring

include hpos hneg hmean in
/-- The imaginary part. -/
lemma im_asymp : Tendsto (fun v => (charFun (P185.realLaw p) v).im / lV v) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hmean
  let r : ℕ → ℝ := fun j => (p (j : ℤ)).toReal - (p (-(j : ℤ))).toReal
  have hr : r =o[atTop] lw := by
    refine (isLittleO_iff_tendsto' (lw_ne.mono fun j h h' => absurd h' h)).2 ?_
    have h1 := hpos.sub hneg
    rw [sub_self] at h1
    refine h1.congr fun j => ?_
    simp only [r]
    rw [sub_div]; rfl
  obtain ⟨h1, h2⟩ := cos_kernel hr
  obtain ⟨h3, h4⟩ := tail_kernel hr
  have h5 := ((id_littleO.tendsto_div_nhds_zero.const_mul C).add h2.tendsto_div_nhds_zero).add
    h4.tendsto_div_nhds_zero
  rw [mul_zero, add_zero, add_zero] at h5
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [h1, h3, small_ev] with v a1 a3 hs
  have hV : 0 < lV v := mul_pos hs.1 (by linarith [hs.2.2])
  rw [norm_div, Real.norm_of_nonneg hV.le, Real.norm_eq_abs, ← mul_div_assoc, ← add_div, ← add_div]
  gcongr
  -- the truncated mean
  set K : ℕ := ⌊v⁻¹⌋₊ with hK
  have hmem (j : ℕ) : j ∈ Finset.range (K + 1) ↔ (j : ℝ) * v ≤ 1 := by
    rw [Finset.mem_range, Nat.lt_succ_iff, hK, Nat.le_floor_iff (by have := hs.1; positivity),
      ← one_div, le_div_iff₀ hs.1]
  have b1 : HasSum (fun j : ℕ => r j * (if (j : ℝ) * v ≤ 1 then (j : ℝ) * v else 0))
      (v * ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal) := by
    have : HasSum (fun j : ℕ => r j * (if (j : ℝ) * v ≤ 1 then (j : ℝ) * v else 0))
        (∑ j ∈ Finset.range (K + 1), r j * (if (j : ℝ) * v ≤ 1 then (j : ℝ) * v else 0)) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by rw [if_neg (fun h => hj ((hmem j).2 h)), mul_zero]
    rw [trunc_mean (fun d => (p d).toReal), Finset.mul_sum]
    rwa [Finset.sum_congr rfl fun j hj => show r j * (if (j : ℝ) * v ≤ 1 then (j : ℝ) * v else 0) =
      v * ((j : ℝ) * ((p (j : ℤ)).toReal - (p (-(j : ℤ))).toReal)) by
        rw [if_pos ((hmem j).1 hj)]; simp only [r]; ring] at this
  have b2 := (charFun_series p v).2.sub b1
  have b3 : ‖(charFun (P185.realLaw p) v).im -
      v * ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal‖ ≤
      ∑' j : ℕ, |r j| * (1 - cos (j * v)) + ∑' j : ℕ, |r j| * (if 1 < j * v then 1 else 0) := by
    rw [← b2.tsum_eq]
    refine tsum_of_norm_bounded (a1.hasSum.add a3.hasSum) fun j => ?_
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_add]
    exact mul_le_mul_of_nonneg_left (sin_split (mul_nonneg (by positivity) hs.1.le)) (abs_nonneg _)
  have b4 : |v * ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal| ≤ C * v := by
    rw [abs_mul, abs_of_pos hs.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC K) hs.1.le
  rw [Real.norm_eq_abs] at b3
  have b5 := abs_sub_abs_le_abs_sub (charFun (P185.realLaw p) v).im
    (v * ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal)
  linarith

include hpos hneg hmean in
/-- `(φ(v) - 1) / (v log (1/v)) → -c π`. -/
lemma charFun_asymp : Tendsto (fun v => (charFun (P185.realLaw p) v - 1) / (lV v : ℂ)) (𝓝[>] 0)
    (𝓝 (((-(c * Real.pi) : ℝ)) : ℂ)) := by
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (re_asymp hpos hneg).neg
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp
    (im_asymp hpos hneg hmean)).mul_const Complex.I
  have h3 := h1.add h2
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
  refine h3.congr fun v => ?_
  simp only [Function.comp]
  push_cast
  conv_rhs => rw [← Complex.re_add_im (charFun (P185.realLaw p) v)]
  ring

/-! ### The norming `n log n` -/

lemma norming {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ((n : ℝ) * log n)⁻¹ * s) atTop (𝓝[>] 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * lV (((n : ℝ) * log n)⁻¹ * s)) atTop (𝓝 s) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < n ∧ 0 < log n := by
    filter_upwards [hn.eventually_gt_atTop 1] with n h
    exact ⟨h, Real.log_pos h⟩
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun n h => ?_⟩
    · have := (tendsto_inv_atTop_zero.comp (hn.atTop_mul_atTop₀ hl)).mul_const s
      simpa [Function.comp_def] using this
    · have h1 := h.2
      have h2 : (0 : ℝ) < n := by linarith [h.1]
      exact show 0 < ((n : ℝ) * log n)⁻¹ * s by positivity
  · have h1 : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.comp_tendsto hl).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => log s / log n) atTop (𝓝 0) := hl.const_div_atTop _
    have h3 := ((h1.sub h2).const_add 1).const_mul s
    rw [sub_zero, add_zero, mul_one] at h3
    refine h3.congr' (hev.mono fun n h => ?_)
    have hn0 : (n : ℝ) ≠ 0 := by linarith [h.1]
    have hl0 := h.2.ne'
    change _ = (n : ℝ) * (((n : ℝ) * log n)⁻¹ * s * -log (((n : ℝ) * log n)⁻¹ * s))
    rw [Real.log_mul (inv_ne_zero (mul_ne_zero hn0 hl0)) hs.ne', Real.log_inv,
      Real.log_mul hn0 hl0]
    field_simp
    ring

include hpos hneg hmean in
lemma pow_limit (s : ℝ) :
    Tendsto (fun n : ℕ => charFun (P185.realLaw p) (((n : ℝ) * log n)⁻¹ * s) ^ n) atTop
      (𝓝 (Complex.exp (-((c * Real.pi * |s| : ℝ) : ℂ)))) := by
  have key {s : ℝ} (hs : 0 < s) :
      Tendsto (fun n : ℕ => charFun (P185.realLaw p) (((n : ℝ) * log n)⁻¹ * s) ^ n) atTop
        (𝓝 (Complex.exp (-((c * Real.pi * s : ℝ) : ℂ)))) := by
    obtain ⟨h1, h2⟩ := norming hs
    have h3 := ((charFun_asymp hpos hneg hmean).comp h1).mul
      ((Complex.continuous_ofReal.tendsto _).comp h2)
    have h4 := Complex.tendsto_one_add_pow_exp_of_tendsto
      (g := fun n : ℕ => charFun (P185.realLaw p) (((n : ℝ) * log n)⁻¹ * s) - 1)
      (t := -((c * Real.pi * s : ℝ) : ℂ)) ?_
    · simpa using h4
    · have e : ((-(c * Real.pi) : ℝ) : ℂ) * (s : ℂ) = -((c * Real.pi * s : ℝ) : ℂ) := by
        push_cast; ring
      rw [e] at h3
      refine h3.congr' ?_
      filter_upwards [h1.eventually small_ev] with n hn
      have hV : lV (((n : ℝ) * log n)⁻¹ * s) ≠ 0 :=
        (mul_pos hn.1 (by linarith [hn.2.2])).ne'
      have hV' : (lV (((n : ℝ) * log n)⁻¹ * s) : ℂ) ≠ 0 := by exact_mod_cast hV
      simp only [Function.comp]
      push_cast
      generalize ((n : ℝ) * log n)⁻¹ * s = v at hV' ⊢
      field_simp
  rcases lt_trichotomy s 0 with h | rfl | h
  · have h1 := (Complex.continuous_conj.tendsto _).comp (key (neg_pos.2 h))
    rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal] at h1
    rw [abs_of_neg h]
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [map_pow, ← charFun_neg, mul_neg, neg_neg]
  · simp
  · rw [abs_of_pos h]; exact key h
end

/-! ### The conclusion -/

lemma cauchy_Ici {γ : ℝ≥0} (hγ : 0 < γ) :
    (cauchyMeasure 0 γ).real (Ici 0) = 1 / 2 ∧ cauchyMeasure 0 γ {0} = 0 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have h0 : cauchyMeasure 0 γ {0} = 0 := by
    rw [cauchy_scale, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have : (fun x : ℝ => (γ : ℝ) * x) ⁻¹' {0} = {0} := by ext x; simp [hγ'.ne']
    rw [this, cauchy_singleton]
  refine ⟨?_, h0⟩
  have h1 : (cauchyMeasure 0 γ).real (Ioi 0) = 1 / 2 := by
    rw [cauchy_scale, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    have : (fun x : ℝ => (γ : ℝ) * x) ⁻¹' Ioi 0 = Ioi 0 := by
      ext x; simp only [mem_preimage, mem_Ioi]; exact mul_pos_iff_of_pos_left hγ'
    rw [this]; exact cauchy_Ioi
  rw [← h1, ← Ioi_insert, ← union_singleton, union_comm, measureReal_def, measureReal_def]
  congr 1
  exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, zero_add]))
    (measure_mono subset_union_right)

/-- **The premise for the walks of (5.1)**, page 77. -/
theorem log_tail_half (p : PMF ℤ) (c : ℝ) (hc : 0 < c)
    (hpos : Tendsto (fun j : ℕ => (p (j : ℤ)).toReal / (Real.log j / (j : ℝ) ^ 2))
      atTop (𝓝 c))
    (hneg : Tendsto (fun j : ℕ => (p (-(j : ℤ))).toReal / (Real.log j / (j : ℝ) ^ 2))
      atTop (𝓝 c))
    (hmean : ∃ C : ℝ, ∀ K : ℕ,
      |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal| ≤ C) :
    Tendsto (fun n : ℕ => ((F05.walkLaw p n).toMeasure {x | 0 ≤ x}).toReal)
      atTop (𝓝 (1 / 2)) := by
  let γ : ℝ≥0 := ⟨c * Real.pi, by positivity⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 (show 0 < c * Real.pi by positivity)
  have hKp (n : ℕ) : IsProbabilityMeasure (P185.killed (P185.realLaw p) univ n) := by
    rw [← P185.walkLaw_real]
    exact (Measure.isProbabilityMeasure_map_iff P185.measurable_castZ.aemeasurable).2 inferInstance
  let ν : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(P185.killed (P185.realLaw p) univ n).map (fun x => ((n : ℝ) * log n)⁻¹ * x),
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨cauchyMeasure 0 γ, inferInstance⟩
  have hlim : Tendsto ν atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun s => ?_
    have h1 := pow_limit hpos hneg hmean s
    have e0 : charFun (ν₀ : Measure ℝ) s = Complex.exp (-((c * Real.pi * |s| : ℝ) : ℂ)) :=
      F04.cauchy_characteristic γ s
    rw [e0]
    refine h1.congr fun n => ?_
    change _ = charFun ((P185.killed (P185.realLaw p) univ n).map _) s
    rw [charFun_map_mul, P185.cf_killed_univ]
  have hfr : (ν₀ : Measure ℝ) (frontier (Ici 0)) = 0 := by
    rw [frontier_Ici]; exact (cauchy_Ici hγ).2
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfr
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2
  have e1 : ((ν₀ : Measure ℝ) (Ici 0)).toReal = 1 / 2 := (cauchy_Ici hγ).1
  rw [e1] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < ((n : ℝ) * log n)⁻¹ := by
    have := Real.log_pos hn'; positivity
  simp only [Function.comp]
  change (((P185.killed (P185.realLaw p) univ n).map _) (Ici 0)).toReal = _
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici, ← P185.walkLaw_real,
    Measure.map_apply P185.measurable_castZ
      ((measurable_const_mul _) measurableSet_Ici)]
  congr 2
  ext x
  simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
  rw [mul_nonneg_iff_of_pos_left ha]
  exact Int.cast_nonneg_iff

/-- **The survival tail for the walks of (5.1)**, page 77. -/
theorem log_tail_survival (p : PMF ℤ) (c : ℝ) (hc : 0 < c)
    (hpos : Tendsto (fun j : ℕ => (p (j : ℤ)).toReal / (Real.log j / (j : ℝ) ^ 2))
      atTop (𝓝 c))
    (hneg : Tendsto (fun j : ℕ => (p (-(j : ℤ))).toReal / (Real.log j / (j : ℝ) ^ 2))
      atTop (𝓝 c))
    (hmean : ∃ C : ℝ, ∀ K : ℕ,
      |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal| ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (F05.wordMeasure p n {w | ∀ k ≤ n, 0 ≤ F05.wordPrefix w k}).toReal ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ) + η) :=
  survival_tail_int p (log_tail_half p c hc hpos hneg hmean)

end CriticalFK.P34
