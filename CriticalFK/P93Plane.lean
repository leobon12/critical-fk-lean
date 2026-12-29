import CriticalFK.P93Scale
import MoT.S03S2AA
import CriticalFK.P93Interval
import CriticalFK.P08LateralCoupling
import LQGMetric.Papers.DFGPS.P3_10Moment
import LQGMetric.Papers.DG.Lemma25Gauss
import LQGMetric.Field.CircleAvgBridge

/-! Uniform negative moments of the boundary mass of the reflected
whole-plane field, on every interval. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A
open LQGMetric (circleAvg)
open InteractingSLE.GFF (IsHarmRep restrictDist)
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

instance W_prob : IsProbabilityMeasure W :=
  ((S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1).prob

/-- A Gaussian tail beats every exponential. -/
theorem gauss_tail {C b : ℝ} (hb : 0 < b) (a : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ENNReal.ofReal (C * Real.exp (-b * Real.log t ^ 2)) ≤
      ENNReal.ofReal (max C 0 * Real.exp (a ^ 2 / (4 * b)) * t ^ (-a)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t ^ (-a) = Real.exp (-(a * Real.log t)) := by
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  rw [h1, mul_assoc, ← Real.exp_add]
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _)
  have h2 : a ^ 2 / (4 * b) + -(a * Real.log t) - -b * Real.log t ^ 2 =
      (2 * b * Real.log t - a) ^ 2 / (4 * b) := by field_simp; ring
  have h3 : 0 ≤ (2 * b * Real.log t - a) ^ 2 / (4 * b) := by positivity
  linarith

/-- The field in the unit disk: a Dirichlet field and a harmonic function
whose supremum has all exponential moments. -/
theorem disk_split {p : ℝ} (hp : 0 < p) :
    ∃ (Z : PlaneField → Fld (ballW (0 : ℝ) 1)) (X : PlaneField → ℝ≥0∞), GFF W Z (fun _ => 0) ∧
      ∫⁻ h, X h ^ p ∂W < ⊤ ∧ ∀ᵐ h ∂W, ∃ g : ℂ → ℝ, ContinuousOn g (Metric.ball ((0 : ℝ) : ℂ) 1) ∧
        restrictField (ballW (0 : ℝ) 1) h = Z h + regular (ballW (0 : ℝ) 1) g ∧
        ∀ z ∈ Metric.closedBall ((0 : ℝ) : ℂ) (1 / 2), ENNReal.ofReal (Real.exp |g z|) ≤ X h := by
  rw [Complex.ofReal_zero]
  obtain ⟨Z, R, hZm, hRm, hdec, hzb, hharm, C, b, hb, ht⟩ := P08.pinned_markov
  let g : PlaneField → ℂ → ℝ := fun h =>
    if H : ∃ g, IsHarmRep (ballW 0 1) (restrictDist (ballW 0 1) (R h)) g then H.choose else 0
  let X : PlaneField → ℝ≥0∞ := fun h =>
    ⨆ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp |g h z|)
  refine ⟨fun h => restrictField (ballW 0 1) (Z h), X, S03S2.gff_iff_zb.2 ⟨inferInstance, hzb⟩, ?_, ?_⟩
  · refine (LQGMetric.DFGPS.lintegral_rpow_le_of_tail W X (p := p) (a := p + 1) (t₀ := 1)
      (C := max C 0 * Real.exp ((p + 1) ^ 2 / (4 * b))) hp (by linarith) (by positivity) le_rfl
      fun t h1 => ?_).trans_lt ENNReal.ofReal_lt_top
    refine le_trans (measure_mono_ae ?_) ((ht (Real.log t) (Real.log_nonneg h1)).trans
      (gauss_tail hb (p + 1) h1))
    filter_upwards [hharm] with h hh hX
    obtain ⟨z, hz⟩ := lt_iSup_iff.1 (show ENNReal.ofReal t < X h from hX)
    obtain ⟨hzK, hz⟩ := lt_iSup_iff.1 hz
    have hg : g h = hh.choose := dite_eq_left hh
    refine ⟨g h, hg ▸ hh.choose_spec, z, hzK, ?_⟩
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 hz
  · filter_upwards [hharm] with h hh
    have hg : g h = hh.choose := dite_eq_left hh
    have hs : IsHarmRep (ballW 0 1) (restrictDist (ballW 0 1) (R h)) (g h) := hg ▸ hh.choose_spec
    refine ⟨g h, fun w hw => (hs.1 w hw).1.continuousAt.continuousWithinAt, ?_, fun z hz =>
      le_iSup₂ (f := fun z (_ : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) =>
        ENNReal.ofReal (Real.exp |g h z|)) z hz⟩
    conv_lhs => rw [hdec h]
    rw [S03S2.rest_add le_top, add_comm]
    congr 1
    rw [Lib.N25_2.restrictField_eq le_top]
    exact S03F2.eq_regular hs.2

theorem half_line (x r : ℝ) : EdgeChart id (halfBallW x r) hWin (Ioo (x - r) (x + r)) univ id :=
  ⟨S03S2.conf_incl fun _ hz => hz.2, flat_half x r, fun _ _ => ⟨mem_univ _, nhdsWithin_le_nhds⟩⟩

/-- The mass of the reflected field, read in a half-disk. -/
theorem line_disk {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (hh : EdgeGood γ univ (refl h))
    {x r a b : ℝ} (hI : Ioo a b ⊆ Ioo (x - r) (x + r)) :
    line γ h (Ioo a b) = mass γ x r (restrictField (ballW x r) h) (Ioo a b) := by
  obtain ⟨-, -, -, h3⟩ := S03A4.edge_chart hγ flat_line hh (half_line x r)
  have h4 := h3 (Ioo a b) hI measurableSet_Ioo
  have hle : halfBallW x r ≤ hWin := fun _ hz => hz.2
  rw [S03S2.chg_incl γ hle, S03S2A.rest_even P95.star_top le_top hle, image_id] at h4
  rw [line_eq, mass_eq, S03S2A.even_rest P95.star_top S03S2.ball_star le_top (S03S2.half_le x r), h4]

theorem even_le (g : ℂ → ℝ) (t : ℝ) : |S03S2.evenFn g t| ≤ 2 * |g t| := by
  have h3 : S03S2.evenFn g t = (√2)⁻¹ * 2 * g t := by
    unfold S03S2.evenFn
    rw [show star (t : ℂ) = t from Complex.conj_ofReal t]; ring
  have h4 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h5 : 0 ≤ (√2)⁻¹ := by positivity
  rw [h3, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg (g t), mul_nonneg h5 (abs_nonneg (g t))]

/-- **Negative moments near the origin.** -/
theorem line_near (hC : S04.U4_2_local_chaos) {a b q : ℝ} (hab : a < b)
    (hI : Ioo a b ⊆ Ioo (-(1 / 2)) (1 / 2)) (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ h, line γ h (Ioo a b) ^ (-q) ∂W ≤ C := by
  have hI1 : Ioo a b ⊆ Ioo ((0 : ℝ) - 1) (0 + 1) :=
    hI.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨γ₀, hγ₀, C, hCt, hb⟩ := open_neg (x := 0) hC one_pos hab hI1 (q := 2 * q) (by linarith)
  obtain ⟨Z, X, hZ, hX, hs⟩ := disk_split (p := 2 * q * 2) (by linarith)
  have hZ0 : GFF W Z fun _ => 0 := hZ
  refine ⟨γ₀, hγ₀, ∫⁻ h, X h ^ (2 * q * 2) ∂W + C, ENNReal.add_lt_top.2 ⟨hX, hCt⟩, fun γ hγ => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
  have key : ∀ᵐ h ∂W, line γ h (Ioo a b) ^ (-q) ≤
      X h ^ (2 * q * 2) + mass γ 0 1 (Z h) (Ioo a b) ^ (-(2 * q)) := by
    filter_upwards [hs, refl_good hγ', ae_edge hγ' hZ0] with h ⟨g, hg, he, hgX⟩ h1 h2
    have e := line_disk hγ' h1 hI1
    change _ = S04.boundaryBelow γ _ (S03F1.evenFld _ _) _ at e
    rw [he, S03S2.even_add S03S2.ball_star (S03S2.half_le 0 1),
      S03S2.even_reg S03S2.ball_star (S03S2.half_le 0 1) hg] at e
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall ((0 : ℝ) : ℂ) (1 / 2)).exists_isMaxOn
      ⟨_, Metric.mem_closedBall_self (by norm_num)⟩
      (hg.mono (Metric.closedBall_subset_ball (by norm_num))).abs
    have h3 := (weyl_bounds (M := 2 * |g w₀|) hγ' (flat_half 0 1) h2
      ((S03S2.evenFn_cont S03S2.ball_star hg).mono (line_sub 0 1)) (J := Ioo a b) measurableSet_Ioo
      fun t ht => (even_le g t).trans (mul_le_mul_of_nonneg_left (hmax (Metric.ball_subset_closedBall
        (real_ball.2 (by simpa using hI ht)))) (by norm_num))).1
    rw [e]
    refine (neg_rpow_le hq h3).trans (add_le_add_left ?_ _)
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (hgX w₀ hw₀) (by linarith))
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_add_right _ ((measurable_massZ (x := 0) (r := 1) hZ0 γ measurableSet_Ioo).pow_const _)]
  gcongr
  rw [mass_law (x := 0) (r := 1) hZ0 γ measurableSet_Ioo]
  exact hb γ hγ

theorem circle_exp {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (s * |circleAvg h ρ 0|)) ∂W < ⊤ := by
  obtain ⟨H, hG, -, hH⟩ := LQGMetric.CircleAvg.exists_isGFFCircleAverage_normalized
    P40.wholePlaneLaw_normalized
  have hm : ∀ s : ℝ, Measurable fun h : PlaneField => ENNReal.ofReal (Real.exp (s * circleAvg h ρ 0)) :=
    fun s => ((LQGMetric.measurable_circleAvg_left ρ 0).const_mul s).exp.ennreal_ofReal
  have hf : ∀ s : ℝ, ∫⁻ h, ENNReal.ofReal (Real.exp (s * circleAvg h ρ 0)) ∂W < ⊤ := fun s => by
    have h1 := LQGMetric.DG.lintegral_exp_circleAvg hG hρ 0 s
    have h2 : ∫⁻ h, ENNReal.ofReal (Real.exp (s * circleAvg h ρ 0)) ∂W =
        ∫⁻ h, ENNReal.ofReal (Real.exp (s * H ρ 0 h)) ∂W := by
      refine lintegral_congr_ae ?_
      filter_upwards [hH ρ hρ 0] with h a
      rw [a]; rfl
    rw [h2, h1]; exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun h => ?_) (b := ∫⁻ h, (ENNReal.ofReal
    (Real.exp (s * circleAvg h ρ 0)) + ENNReal.ofReal (Real.exp (-s * circleAvg h ρ 0))) ∂W) ?_
  · rcases abs_cases (circleAvg h ρ 0) with ⟨e, -⟩ | ⟨e, -⟩
    · simp only [e]; exact le_self_add
    · simp only [e, mul_neg, neg_mul]; exact le_add_self
  · rw [lintegral_add_left (hm s)]
    exact ENNReal.add_lt_top.2 ⟨hf s, hf (-s)⟩

/-- **Negative moments on every interval.** -/
theorem line_neg (hC : S04.U4_2_local_chaos) {a b q : ℝ} (hab : a < b) (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ h, line γ h (Ioo a b) ^ (-q) ∂W ≤ C := by
  let ρ : ℝ := 2 * (|a| + |b| + 1)
  have hρ : 0 < ρ := by positivity
  obtain ⟨γ₀, hγ₀, C, hCt, hb⟩ := line_near hC (a := a / ρ) (b := b / ρ) (q := 2 * q)
    ((div_lt_div_iff_of_pos_right hρ).2 hab) (Ioo_subset_Ioo
      (by rw [le_div_iff₀ hρ]; linarith [neg_abs_le a, abs_nonneg b, show ρ = 2 * (|a| + |b| + 1) from rfl])
      (by rw [div_le_iff₀ hρ]; linarith [le_abs_self b, abs_nonneg a, show ρ = 2 * (|a| + |b| + 1) from rfl]))
    (by linarith)
  let L : ℝ := 2 * |Real.log ρ|
  refine ⟨γ₀, hγ₀, ∫⁻ h, ENNReal.ofReal (Real.exp (2 * q * L)) *
    ENNReal.ofReal (Real.exp (2 * q * 2 * |circleAvg h ρ 0|)) ∂W + C, ENNReal.add_lt_top.2 ⟨?_, hCt⟩,
    fun γ hγ => ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (circle_exp hρ _)
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
  have hm : Measurable fun h => line γ (zoom ρ 0 h) (Ioo (a / ρ) (b / ρ)) ^ (-(2 * q)) :=
    ((measurable_line γ measurableSet_Ioo).comp (measurable_zoom ρ 0)).pow_const _
  have h5 : ∫⁻ h, line γ (zoom ρ 0 h) (Ioo (a / ρ) (b / ρ)) ^ (-(2 * q)) ∂W ≤ C := by
    refine le_trans (le_of_eq ?_) (hb γ hγ)
    conv_rhs => rw [← zoom_law hρ 0]
    rw [lintegral_map ((measurable_line γ measurableSet_Ioo).pow_const _) (measurable_zoom ρ 0)]
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_add_right _ hm).trans_le (add_le_add_right h5 _))
  filter_upwards [line_scale hγ' hρ 0] with h h1
  have h2 := h1 (a / ρ) (b / ρ)
  rw [zero_add, zero_add, mul_div_cancel₀ _ hρ.ne', mul_div_cancel₀ _ hρ.ne'] at h2
  have h3 : ENNReal.ofReal (Real.exp (-(2 * |circleAvg h ρ 0| + L))) *
      line γ (zoom ρ 0 h) (Ioo (a / ρ) (b / ρ)) ≤ line γ h (Ioo a b) := by
    rw [h2]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    have h6 := gQ hγ'
    have h7 : -(2 * |circleAvg h ρ 0|) ≤ γ / 2 * (√2 * circleAvg h ρ 0) := by
      have h8 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h9 : γ / 2 * √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, hγ'.1, hγ'.2]
      have h0 : 0 ≤ γ / 2 * √2 := mul_nonneg (by linarith [hγ'.1]) (Real.sqrt_nonneg 2)
      rw [← mul_assoc]
      nlinarith [neg_abs_le (circleAvg h ρ 0), abs_nonneg (circleAvg h ρ 0)]
    have h8 : -L ≤ γ / 2 * MoT.Q γ * Real.log ρ := by
      have := neg_abs_le (Real.log ρ)
      have := abs_nonneg (Real.log ρ)
      change -(2 * |Real.log ρ|) ≤ _
      nlinarith
    simp only [Complex.ofReal_zero]
    linarith
  refine (neg_rpow_le hq h3).trans (add_le_add_left (le_of_eq ?_) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- **Negative moments, uniform over the intervals of the coarse estimate.** -/
theorem line_unif (hC : S04.U4_2_local_chaos) {d D q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ a b : ℝ, 0 < a → a ≤ D →
      d ≤ b - a → ∫⁻ h, line γ h (Ioo a b) ^ (-q) ∂W ≤ C := by
  have hcell : ∀ N : ℕ, ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ k < N,
      ∫⁻ h, line γ h (Ioo (k * (d / 2)) ((k + 1) * (d / 2))) ^ (-q) ∂W ≤ C := by
    intro N
    induction N with
    | zero => exact ⟨0, ⟨le_rfl, two_pos⟩, 0, ENNReal.zero_lt_top, fun _ _ k hk => absurd hk (by omega)⟩
    | succ N ih =>
      obtain ⟨g₁, hg₁, C₁, hC₁, h1⟩ := ih
      obtain ⟨g₂, hg₂, C₂, hC₂, h2⟩ := line_neg hC (a := N * (d / 2)) (b := (N + 1) * (d / 2))
        (by nlinarith) hq
      refine ⟨max g₁ g₂, ⟨le_max_of_le_left hg₁.1, max_lt hg₁.2 hg₂.2⟩, max C₁ C₂, max_lt hC₁ hC₂,
        fun γ hγ k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact (h1 γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩ k h).trans (le_max_left _ _)
      · exact (h2 γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩).trans (le_max_right _ _)
  obtain ⟨γ₀, hγ₀, C, hCt, h⟩ := hcell (⌈D / (d / 2)⌉₊ + 1)
  refine ⟨γ₀, hγ₀, C, hCt, fun γ hγ a b ha haD hab => ?_⟩
  have hd2 : 0 < d / 2 := by linarith
  have h1 := Nat.le_ceil (a / (d / 2))
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ a / (d / 2) by positivity)
  refine le_trans (lintegral_mono fun h => neg_antitone hq (measure_mono ?_))
    (h γ hγ ⌈a / (d / 2)⌉₊ (Nat.lt_succ_of_le (Nat.ceil_mono (by gcongr))))
  rw [div_le_iff₀ hd2] at h1
  have h3 : ((⌈a / (d / 2)⌉₊ : ℝ) - 1) * (d / 2) < a := by
    rw [← lt_div_iff₀ hd2]; linarith
  exact Ioo_subset_Ioo h1 (by linarith)

end CriticalFK.P93
