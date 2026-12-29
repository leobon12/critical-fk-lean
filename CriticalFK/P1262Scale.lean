import CriticalFK.P511PlanDefs
import CriticalFK.P398Scales

/-! P1262: spatial multiplication is jointly continuous in J1, and the unit
`Q` whose clock is exactly a given time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1262
open S08

def scale (c : ℝ) (x : VectorPath) : VectorPath :=
  ⟨fun t => c • x t, x.cadlag.continuous_comp (continuous_const_smul c)⟩

lemma scale_apply (c : ℝ) (x : VectorPath) (t : ℝ≥0) : scale c x t = c • x t := rfl

theorem continuous_scale : Continuous fun p : ℝ × VectorPath => scale p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨c, x⟩ => ?_
  refine GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε T => ?_
  obtain ⟨B, hB, hx⟩ := x.exists_bound T
  let η := min ε (ε / (2 * (|c| + 1)))
  have hη : 0 < η := by positivity
  let ρ := min 1 (ε / (2 * (B + 1)))
  have hρ : 0 < ρ := by positivity
  have h1 : ∀ᶠ p : ℝ × VectorPath in 𝓝 (c, x), |p.1 - c| < ρ :=
    (continuous_fst.tendsto (c, x)).eventually (Metric.ball_mem_nhds c hρ)
  have h2 := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1
    (continuous_snd.tendsto (c, x)) η hη T
  filter_upwards [h1, h2] with p hp ⟨l, hl, hd⟩
  refine ⟨l, fun t => (hl t).trans (min_le_left _ _), fun t ht => ?_⟩
  have hd' := hd t ht
  have hb := hx t ht
  rw [dist_eq_norm] at hd'
  change dist (p.1 • p.2 (l t)) (c • x t) ≤ ε
  rw [dist_eq_norm, show p.1 • p.2 (l t) - c • x t =
    p.1 • (p.2 (l t) - x t) + (p.1 - c) • x t by rw [smul_sub, sub_smul]; abel]
  have hp1 : |p.1| ≤ |c| + 1 := by
    have := abs_sub_abs_le_abs_sub p.1 c
    linarith [min_le_left 1 (ε / (2 * (B + 1)))]
  calc _ ≤ |p.1| * ‖p.2 (l t) - x t‖ + |p.1 - c| * ‖x t‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|c| + 1) * (ε / (2 * (|c| + 1))) + ε / (2 * (B + 1)) * (B + 1) := by
        gcongr
        · exact hd'.trans (min_le_right _ _)
        · exact hp.le.trans (min_le_right _ _)
        · linarith
    _ = ε := by field_simp; ring

/-- The unit with a prescribed clock. -/
lemma exists_unit {r : ℝ} (hr : 20 ≤ r) : ∃ Q : ℝ, Real.exp 1 ≤ Q ∧ F05.peelingTime Q = r := by
  obtain ⟨h9, h10⟩ := P398.pi_sq_bounds
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hr1 : Real.exp 1 ≤ r ^ 2 := by nlinarith
  have hc : ContinuousOn F05.peelingTime (Icc (Real.exp 1) (r ^ 2)) := by
    unfold F05.peelingTime
    refine ContinuousOn.div (by fun_prop) (Real.continuousOn_log.mono fun x hx => ?_) fun x hx => ?_
    · exact (he0.trans_le hx.1).ne'
    · have : 1 ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (he0.trans_le hx.1)]; exact hx.1
      linarith
  have h1 : F05.peelingTime (Real.exp 1) ≤ r := by
    rw [F05.peelingTime, Real.log_exp, div_one]; nlinarith
  have h2 : r ≤ F05.peelingTime (r ^ 2) := by
    have hl : 0 < Real.log (r ^ 2) := Real.log_pos (by nlinarith)
    have hl' : Real.log (r ^ 2) ≤ 2 * r := by
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (show 0 < r by linarith)]
    rw [F05.peelingTime, le_div_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hl' (show 0 ≤ r by linarith)]
  obtain ⟨Q, hQ, h⟩ := intermediate_value_Icc hr1 hc ⟨h1, h2⟩
  exact ⟨Q, hQ.1, h⟩

/-- The two units: `Q ≤ 2 P`, and `Q` tends to infinity with `r`. -/
lemma unit_bounds {Q r : ℝ} (hQ : Real.exp 1 ≤ Q) (h : F05.peelingTime Q = r) :
    Q ≤ 2 * ((2 / Real.pi ^ 2) * r * Real.log r) ∧ r ≤ 5 * Q := by
  obtain ⟨h9, h10⟩ := P398.pi_sq_bounds
  have hQ0 : 0 < Q := (Real.exp_pos 1).trans_le hQ
  have hL : 1 ≤ Real.log Q := by rwa [Real.le_log_iff_exp_le hQ0]
  have hL0 : 0 < Real.log Q := by linarith
  have hr : r = Real.pi ^ 2 / 2 * (Q / Real.log Q) := by rw [← h, F05.peelingTime]; ring
  have hlr : Real.log Q / 2 ≤ Real.log r := by
    rw [hr, Real.log_mul (by positivity) (by positivity), Real.log_div hQ0.ne' hL0.ne']
    have h1 : 0 ≤ Real.log (Real.pi ^ 2 / 2) := Real.log_nonneg (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.log Q / 2 by positivity)
    rw [Real.log_div hL0.ne' (by norm_num)] at h2
    linarith [Real.log_two_lt_d9]
  constructor
  · have h3 : 2 / Real.pi ^ 2 * r = Q / Real.log Q := by rw [hr]; field_simp
    rw [h3]
    calc Q = 2 * (Q / Real.log Q * (Real.log Q / 2)) := by field_simp
      _ ≤ _ := by gcongr
  · rw [hr]
    have : Q / Real.log Q ≤ Q := div_le_self hQ0.le hL
    have h4 : 0 < Q / Real.log Q := by positivity
    nlinarith

end CriticalFK.P1262
