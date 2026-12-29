import CriticalFK.P93Scale
import CriticalFK.P93Interval
import CriticalFK.P08LateralCoupling
import CriticalFK.P98Lateral
import LQGMetric.Papers.DFGPS.P3_10Moment
import MoT.S11ZGB
import MoT.S04C1G

/-! P98: Lemma 4.1 (positive moments) for one band of the edge of the free field on the half-plane.
The disk decomposition is the one of `P93Plane.disk_split`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A
open InteractingSLE.GFF (IsHarmRep restrictDist)
open scoped NNReal ENNReal
set_option autoImplicit false
namespace CriticalFK.P98

theorem W_probability : IsProbabilityMeasure P93.W :=
  ((S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1).prob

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

open Classical in
/-- The field in the unit disk: a Dirichlet field and a harmonic function with all exponential moments. -/
theorem disk_split {p : ℝ} (hp : 0 < p) :
    ∃ (Z : PlaneField → Fld (ballW (0 : ℝ) 1)) (X : PlaneField → ℝ≥0∞), GFF P93.W Z (fun _ => 0) ∧
      ∫⁻ h, X h ^ p ∂P93.W < ⊤ ∧ ∀ᵐ h ∂P93.W, ∃ g : ℂ → ℝ, ContinuousOn g (Metric.ball ((0 : ℝ) : ℂ) 1) ∧
        restrictField (ballW (0 : ℝ) 1) h = Z h + regular (ballW (0 : ℝ) 1) g ∧
        ∀ z ∈ Metric.closedBall ((0 : ℝ) : ℂ) (1 / 2), ENNReal.ofReal (Real.exp |g z|) ≤ X h := by
  have := W_probability
  rw [Complex.ofReal_zero]
  obtain ⟨Z, R, hZm, hRm, hdec, hzb, hharm, C, b, hb, ht⟩ := P08.pinned_markov
  let g : PlaneField → ℂ → ℝ := fun h =>
    if H : ∃ g, IsHarmRep (ballW 0 1) (restrictDist (ballW 0 1) (R h)) g then H.choose else 0
  let X : PlaneField → ℝ≥0∞ := fun h =>
    ⨆ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp |g h z|)
  refine ⟨fun h => restrictField (ballW 0 1) (Z h), X, S03S2.gff_iff_zb.2 ⟨inferInstance, hzb⟩, ?_, ?_⟩
  · refine (LQGMetric.DFGPS.lintegral_rpow_le_of_tail P93.W X (p := p) (a := p + 1) (t₀ := 1)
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
theorem line_disk {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (hh : EdgeGood γ univ (P93.refl h))
    {x r : ℝ} {J : Set ℝ} (hJ : MeasurableSet J) (hI : J ⊆ Ioo (x - r) (x + r)) :
    P93.line γ h J = P93.mass γ x r (restrictField (ballW x r) h) J := by
  obtain ⟨-, -, -, h3⟩ := S03A4.edge_chart hγ P93.flat_line hh (half_line x r)
  have h4 := h3 J hI hJ
  have hle : halfBallW x r ≤ hWin := fun _ hz => hz.2
  rw [S03S2.chg_incl γ hle, S03S2A.rest_even P95.star_top le_top hle, image_id] at h4
  rw [P93.line_eq, P93.mass_eq, S03S2A.even_rest P95.star_top S03S2.ball_star le_top (S03S2.half_le x r), h4]

theorem even_le (g : ℂ → ℝ) (t : ℝ) : |S03S2.evenFn g t| ≤ 2 * |g t| := by
  have h3 : S03S2.evenFn g t = (√2)⁻¹ * 2 * g t := by
    unfold S03S2.evenFn
    rw [show star (t : ℂ) = t from Complex.conj_ofReal t]; ring
  have h4 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h5 : 0 ≤ (√2)⁻¹ := by positivity
  rw [h3, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg (g t), mul_nonneg h5 (abs_nonneg (g t))]

theorem edge_univ (γ : ℝ) {h : HField} (hh : EdgeGood γ univ h) :
    qLen γ h = (edgeLen γ univ h).restrict {0}ᶜ := by
  have h1 := (S03A4.edge_restrict (W := hWin) (I := {0}ᶜ) le_rfl S03A6B.flat0 (subset_univ _) hh.lim).2
  rwa [Lib.N21_2.restrictField_self, edgeLen_half] at h1

theorem band_small : S04C1.bd ℝ (-4) ⊆ Icc (-(1 / 2)) (1 / 2) := by
  intro t ht
  have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h8 : Real.exp (-4 + 1) * (Real.exp 1 * Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h9 : (8 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith [mul_le_mul h7 h7 (by norm_num) (by positivity)]
  have h10 := Real.exp_pos (-4 + 1)
  have h11 : |t| ≤ Real.exp (-4 + 1) := ht.2
  exact abs_le.1 (by nlinarith)

theorem free_plane0 : freeLaw = P93.W.map P93.refl := by
  have h1 : S03F1.IsGauss ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ) P93.W id :=
    (S03F1.gauss_circ_iff measurable_id).2 P40.wholePlaneLaw_normalized
  have h2 := h1.map_eq
  rw [Measure.map_id] at h2
  rw [h2]
  exact S11ZG.half_eq

theorem free_edge (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h : HField, ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ h (S04C1.bd ℝ (-4))) ^ q ∂freeLaw ≤ C := by
  have := W_probability
  have hI : Icc (-(1 / 2)) (1 / 2) ⊆ Ioo ((0 : ℝ) - 1) (0 + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨p, hp, γ₀, hγ₀, C, hCt, hb⟩ := P93.compact_pos (x := 0) (r := 1) hC one_pos isCompact_Icc hI
  let q : ℝ := min p 1 / 2
  have hq : 0 < q := half_pos (lt_min hp one_pos)
  have hq2 : 2 * q ≤ p := by have := min_le_left p 1; show 2 * (min p 1 / 2) ≤ p; linarith
  have hq1 : q ≤ 1 := by have := min_le_right p 1; show min p 1 / 2 ≤ 1; linarith
  obtain ⟨Z, X, hZ, hX, hs⟩ := disk_split (p := 2 * q * 2) (by linarith)
  have hZ0 : GFF P93.W Z fun _ => 0 := hZ
  refine ⟨q, γ₀, hq, hq1, hγ₀, ∫⁻ h, X h ^ (2 * q * 2) ∂P93.W + (1 + C),
    ENNReal.add_lt_top.2 ⟨hX, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCt⟩⟩, fun γ hγ => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
  have hJ : MeasurableSet (S04C1.bd ℝ (-4)) := (isClosed_Icc.preimage continuous_norm).measurableSet
  have key : ∀ᵐ h ∂P93.W, ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (P93.refl h) (S04C1.bd ℝ (-4))) ^ q ≤
      X h ^ (2 * q * 2) + (1 + P93.mass γ 0 1 (Z h) (Icc (-(1 / 2)) (1 / 2)) ^ p) := by
    filter_upwards [hs, P93.refl_good hγ', ae_edge hγ' hZ0] with h ⟨g, hg, he, hgX⟩ h1 h2
    have e : P93.line γ h (S04C1.bd ℝ (-4)) = S04.boundaryBelow γ (Ioo ((0 : ℝ) - 1) (0 + 1))
        (S03F1.evenFld (halfBallW 0 1) (restrictField (ballW (0 : ℝ) 1) h)) (S04C1.bd ℝ (-4)) :=
      line_disk hγ' h1 (x := 0) (r := 1) hJ (band_small.trans hI)
    rw [he, S03S2.even_add S03S2.ball_star (S03S2.half_le 0 1),
      S03S2.even_reg S03S2.ball_star (S03S2.half_le 0 1) hg] at e
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall ((0 : ℝ) : ℂ) (1 / 2)).exists_isMaxOn
      ⟨_, Metric.mem_closedBall_self (by norm_num)⟩
      (hg.mono (Metric.closedBall_subset_ball (by norm_num))).abs
    have h3 := (P93.weyl_bounds (M := 2 * |g w₀|) hγ' (flat_half 0 1) h2
      ((S03S2.evenFn_cont S03S2.ball_star hg).mono (line_sub 0 1)) hJ
      fun t ht => (even_le g t).trans (mul_le_mul_of_nonneg_left (hmax (by
        rw [Complex.ofReal_zero, mem_closedBall_zero_iff, Complex.norm_real]
        exact abs_le.2 (band_small ht))) (by norm_num))).2
    have h4 : (ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (P93.refl h) (S04C1.bd ℝ (-4)) ≤ P93.line γ h (S04C1.bd ℝ (-4)) := by
      rw [P93.line_eq, edge_univ γ h1]
      exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
    rw [e] at h4
    set m := P93.mass γ 0 1 (Z h) (Icc (-(1 / 2)) (1 / 2)) with hm
    have h5 : (ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (P93.refl h) (S04C1.bd ℝ (-4)) ≤ X h ^ (2 : ℝ) * m := by
      refine h4.trans (h3.trans (mul_le_mul' ?_ (measure_mono band_small)))
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (hgX w₀ hw₀) two_pos.le)
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; ring
    have h6 : ∀ a b : ℝ≥0∞, a * b ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := fun a b => by
      rw [ENNReal.rpow_two, ENNReal.rpow_two, sq, sq]
      rcases le_total a b with h | h
      · exact (mul_le_mul_left h b).trans le_add_self
      · exact (mul_le_mul_right h a).trans le_self_add
    calc _ ≤ (X h ^ (2 : ℝ) * m) ^ q := ENNReal.rpow_le_rpow h5 hq.le
      _ = X h ^ (2 * q) * m ^ q := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]
      _ ≤ (X h ^ (2 * q)) ^ (2 : ℝ) + (m ^ q) ^ (2 : ℝ) := h6 _ _
      _ ≤ _ := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          gcongr
          rcases le_total m 1 with h | h
          · exact (ENNReal.rpow_le_one h (by linarith)).trans le_self_add
          · exact (ENNReal.rpow_le_rpow_of_exponent_le h (by linarith)).trans le_add_self
  have hmeas : Measurable fun h : HField => ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ h (S04C1.bd ℝ (-4))) ^ q := by
    have h1 : Measurable (fun h : HField => edgeLen γ {0}ᶜ h) := ((S03A2M.choice_borel γ).2 _ _ S03A6B.flat0).1
    simp only [edgeLen_half] at h1
    exact (((Measure.measurable_coe hJ).comp h1).const_mul _).pow_const q
  rw [free_plane0, lintegral_map hmeas P93.measurable_refl]
  refine (lintegral_mono_ae key).trans ?_
  have hmZ := (P93.measurable_massZ (x := 0) (r := 1) hZ0 γ (measurableSet_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).pow_const p
  rw [lintegral_add_right (fun h => X h ^ (2 * q * 2))
    (g := fun h => 1 + P93.mass γ 0 1 (Z h) (Icc (-(1 / 2)) (1 / 2)) ^ p) (measurable_const.add hmZ),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  gcongr
  rw [P93.mass_law (x := 0) (r := 1) hZ0 γ measurableSet_Icc]
  exact hb γ hγ

end CriticalFK.P98
