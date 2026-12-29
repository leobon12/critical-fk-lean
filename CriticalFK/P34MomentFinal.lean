import CriticalFK.P34Moment

/-! Pages 207–208: the fractional moment of the maximum on the survival event. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

/-- The dyadic layers of `1 + M^θ`. -/
lemma layer {M θ : ℝ} (h0 : 0 ≤ M) (hθ : 0 < θ) :
    ENNReal.ofReal (1 + M ^ θ) ≤
      2 + ∑' k : ℕ, (if (2 : ℝ) ^ k < M then ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ θ) else 0) := by
  rcases le_or_gt M 1 with h | h
  · refine le_trans ?_ le_self_add
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.rpow_le_one h0 h hθ.le
    linarith
  · have hex : ∃ n : ℕ, M ≤ (2 : ℝ) ^ n :=
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop M).exists
    classical
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) (fun h2 => by
      have := Nat.find_spec hex; rw [h2, pow_zero] at this; linarith)
    have h1 : M ≤ (2 : ℝ) ^ (k + 1) := by
      have := Nat.find_spec hex; rwa [hk] at this
    have h2 : (2 : ℝ) ^ k < M := not_le.1 (Nat.find_min hex (by omega))
    have h3 := ENNReal.le_tsum (f := fun k : ℕ =>
      if (2 : ℝ) ^ k < M then ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ θ) else 0) k
    rw [if_pos h2] at h3
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    refine add_le_add one_le_two (le_trans (ENNReal.ofReal_le_ofReal ?_) h3)
    exact Real.rpow_le_rpow h0 h1 hθ.le

/-- A weak tail bound of order one on `A` gives the moments of order below one on `A`. -/
lemma moment_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : Ω → ℝ}
    (hM : Measurable M) (h0 : ∀ ω, 0 ≤ M ω) {A : Set Ω} {a K θ : ℝ} (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hθ : 0 < θ) (hθ1 : θ < 1) (hA : μ A ≤ ENNReal.ofReal a)
    (htail : ∀ k : ℕ, μ (A ∩ {ω | (2 : ℝ) ^ k < M ω}) ≤ ENNReal.ofReal (K / 2 ^ k)) :
    ∫⁻ ω in A, ENNReal.ofReal (1 + M ω ^ θ) ∂μ ≤
      ENNReal.ofReal (2 * a + K * (2 ^ θ / (1 - 2 ^ (θ - 1)))) := by
  have hset (k : ℕ) : MeasurableSet {ω | (2 : ℝ) ^ k < M ω} := measurableSet_lt measurable_const hM
  set r : ℝ := (2 : ℝ) ^ (θ - 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm (k : ℕ) : ((2 : ℝ) ^ (k + 1)) ^ θ * (K / 2 ^ k) = K * 2 ^ θ * r ^ k := by
    have e1 : r ^ k = ((2 : ℝ) ^ k) ^ θ / 2 ^ k := by
      rw [hr, Real.rpow_sub (by norm_num), Real.rpow_one, div_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm θ, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e1, pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
    ring
  have hsum := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (K * 2 ^ θ)
  calc _ ≤ ∫⁻ ω in A, (2 + ∑' k : ℕ, {ω | (2 : ℝ) ^ k < M ω}.indicator
          (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ θ)) ω) ∂μ := by
        refine lintegral_mono fun ω => (layer (h0 ω) hθ).trans (le_of_eq ?_)
        simp only [indicator_apply, mem_ofPred_eq]
    _ = 2 * μ A + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ θ) *
          μ (A ∩ {ω | (2 : ℝ) ^ k < M ω}) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_tsum fun k => (measurable_const.indicator (hset k)).aemeasurable]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hset k), Measure.restrict_apply (hset k), inter_comm]
    _ ≤ 2 * ENNReal.ofReal a + ∑' k : ℕ, ENNReal.ofReal (K * 2 ^ θ * r ^ k) := by
        gcongr with k
        rw [← hterm, ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact htail k
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (inv_nonneg.2 (by linarith)))]
        congr 2
        rw [div_eq_mul_inv, mul_assoc]

/-- **Survival together with a large maximum, and its fractional moment**, pages 207–208. -/
theorem cauchy_survival_moment : S22.U11_5c := by
  intro l θ C₀ c hl hl2 hθ hθ1 _ hc
  obtain ⟨C, hC, H⟩ := cauchy_survival l c hl hl2 hc
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  set q : ℝ := (2 : ℝ) ^ (-((1 - l) / 2)) with hq
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq1' : 0 < 1 - q := by linarith
  set K : ℝ := C * 16 * c / (1 - q) ^ 2 with hKd
  have hK : 0 < K := by positivity
  set G : ℝ := 2 ^ θ / (1 - 2 ^ (θ - 1)) with hGd
  have hG : 0 < G := by
    have : (2 : ℝ) ^ (θ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  refine ⟨K + 2 * C + K * G, by positivity, ?_⟩
  intro Ω _ μ _ X hX hlaw u hu _
  obtain ⟨Y, hm, hcad, h0, hY, hXY⟩ := exists_regular hX
  have hfun : ∀ᵐ ω ∂μ, (fun t => X t ω) = fun t => Y t ω := hXY.mono fun ω h => funext h
  have hlawY (t : ℝ≥0) : μ.map (Y t) = cauchyMeasure 0 (c * t) := by
    rw [← hlaw t]; exact Measure.map_congr (hXY.mono fun ω h => (h t).symm)
  have hul : 0 < u ^ l := by positivity
  have hsurv (t : ℝ≥0) (ht : 0 < t) :
      μ {ω | S22.pathSurvives (fun s => Y s ω) t u} ≤ ENNReal.ofReal (C * (u / t) ^ l) := by
    refine (H Ω μ inferInstance Y hY hlawY t u ht hu).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact min_le_right _ _
  have hJ (z : ℝ) (hz : 0 < z) := joint_tail hm hcad h0 hY hlawY (by linarith) hC hu hz hsurv
  rw [← hq, ← hKd] at hJ
  constructor
  · intro z hz
    have e : μ {ω | S22.pathSurvives (fun t => X t ω) 1 u ∧ z < S22.pathMaximum (fun t => X t ω) 1} =
        μ {ω | S22.pathSurvives (fun t => Y t ω) 1 u ∧
          z < S22.pathMaximum (fun t => Y t ω) 1} := by
      refine measure_congr ?_
      filter_upwards [hfun] with ω hω
      apply propext
      change (S22.pathSurvives (fun t => X t ω) 1 u ∧ z < S22.pathMaximum (fun t => X t ω) 1) ↔
        (S22.pathSurvives (fun t => Y t ω) 1 u ∧ z < S22.pathMaximum (fun t => Y t ω) 1)
      rw [hω]
    rw [e]
    refine (hJ z (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_div_assoc]
    have : 0 ≤ u ^ l / z := by positivity
    refine mul_le_mul_of_nonneg_right ?_ this
    have : 0 < K * G := by positivity
    linarith
  · have e : {ω | S22.pathSurvives (fun t => X t ω) 1 u} =ᵐ[μ]
        {ω | S22.pathSurvives (fun t => Y t ω) 1 u} := by
      filter_upwards [hfun] with ω hω
      apply propext
      change S22.pathSurvives (fun t => X t ω) 1 u ↔ S22.pathSurvives (fun t => Y t ω) 1 u
      rw [hω]
    have e2 : ∀ᵐ ω ∂(μ.restrict {ω | S22.pathSurvives (fun t => Y t ω) 1 u}),
        ENNReal.ofReal (1 + (S22.pathMaximum (fun t => X t ω) 1) ^ θ) =
          ENNReal.ofReal (1 + (S22.pathMaximum (fun t => Y t ω) 1) ^ θ) :=
      ae_restrict_of_ae (hfun.mono fun ω hω => by rw [hω])
    rw [setLIntegral_congr e, lintegral_congr_ae e2]
    have hcabs (ω : Ω) : IsCadlag fun s => |Y s ω| := (hcad ω).continuous_comp continuous_abs
    have hMm : Measurable fun ω => S22.pathMaximum (fun s => Y s ω) 1 :=
      measurable_sup (Y := fun s ω => |Y s ω|) (fun s => (hm s).abs) hcabs 1
    have hM0 (ω : Ω) : 0 ≤ S22.pathMaximum (fun s => Y s ω) 1 :=
      sup_nonneg (hcabs ω) (by simp [h0]) 1
    refine (moment_of_tail hMm hM0 (a := C * u ^ l) (K := K * u ^ l) (by positivity)
      (by positivity) hθ hθ1 ?_ fun k => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · simpa using hsurv 1 one_pos
    · have := hJ (2 ^ k) (by positivity)
      rwa [← mul_div_assoc] at this
    · have : 0 < K * u ^ l := by positivity
      rw [← hGd]
      nlinarith

end CriticalFK.P34
