import CriticalFK.P93Shifted
import CriticalFK.P93Moments

/-! The normalized coarse mass is the mass of the rescaled field; its
negative moments under the realized tilts, up to the critical value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A
open LQGMetric (circleAvg)
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

/-- The folded field on the half-plane. -/
def half (h : PlaneField) : HField := restrictField hWin (P95.fold h)

theorem half_eq (h : PlaneField) :
    half h = refl h + regular hWin fun _ => √2 * -circleAvg h 4 0 := by
  rw [half, P95.fold, S03S2A.rest_even P95.star_top le_top le_top, ← refl_shift]

theorem measurable_half : Measurable half :=
  (Lib.N2_3R.measurable_restrictField le_top).comp P95.measurable_fold

theorem half_loc : LocGFFEdge hWin univ (W.map half) := by
  have h1 : S03F1.IsFree ⊤ S03F1.kerC W id :=
    (S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  have h2 := h1.shift (X := fun h => -circleAvg h 4 0)
    (LQGMetric.measurable_circleAvg_left 4 0).neg.aemeasurable
  have h3 := h2.even P95.star_top (le_top (a := hWin)) (S03F1.ker_kerC ⊤) fun z w => by
    rw [S03F1.kerC_star, star_star]
  rw [show (fun z w => S03F1.kerC z w + S03F1.kerC z (star w)) = S03F1.kerH from
    funext fun z => funext fun w => (S03F1.kerH_eq z w).symm] at h3
  have h4 := S03S2.edge_free h3 univ
  refine (congrArg (LocGFFEdge hWin univ) (congrArg (fun F => W.map F) (funext fun h => ?_))).mp h4
  rw [half, P95.fold, S03S2A.rest_even P95.star_top le_top le_top]
  rfl

/-- The factor which normalizes the coarse mass. -/
def fac (x ρ γ : ℝ) (h : PlaneField) : ℝ :=
  Real.exp (-(γ / 2 * (obs x ρ h + MoT.Q γ * Real.log ρ)))

/-- **The normalized mass is the mass of the rescaled field.** -/
theorem fac_mass {γ ρ : ℝ} (hγ : γ ∈ Ioo 0 2) (hρ : 0 < ρ) (x : ℝ) : ∀ᵐ h ∂W, ∀ a b : ℝ,
    ENNReal.ofReal (fac x ρ γ h) *
      S04.boundaryBelow γ univ (half h) (Ioo (x + ρ * a) (x + ρ * b)) =
        line γ (zoom ρ x h) (Ioo a b) := by
  filter_upwards [line_scale hγ hρ x, refl_good hγ] with h h1 h2 a b
  have h3 := below_const flat_line h2 (√2 * -circleAvg h 4 0) (Ioo (x + ρ * a) (x + ρ * b))
  rw [half_eq, h3]
  change _ * (_ * line γ h _) = _
  rw [h1 a b, ← mul_assoc, ← mul_assoc, fac, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  convert one_mul _
  rw [← ENNReal.ofReal_one, ← Real.exp_zero]
  congr 2
  unfold obs
  ring

/-- The estimate for the realized tilt, for all `γ ≤ 2`. -/
theorem coarse_bound (hC : S04.U4_2_local_chaos) {q Λ d D : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hD : 0 ≤ D) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioc γ₀ 2, ∀ ρ x lam a b : ℝ, 0 < ρ → ρ ≤ 1 →
      |x| ≤ 1 / 2 → |lam| ≤ Λ → 0 < a → b ≤ D → d ≤ b - a →
      ∫⁻ h, (ENNReal.ofReal (fac x ρ γ h) * S04.boundaryInitial γ univ (half h)
        (Ioo (x + ρ * a) (x + ρ * b))) ^ (-q) ∂tiltW x ρ lam ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hCt, hb⟩ := zoom_neg hC (Λ := Λ) (d := d / 2) (by linarith) hD hq
  refine ⟨γ₀, hγ₀, C, hCt, fun γ hγ ρ x lam a b hρ hρ1 hx hlam ha hbD hab => ?_⟩
  have hac := tiltW_ac x ρ lam
  have := tiltW_prob x hρ lam
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · simp only [initial_two]
    have hm : ∀ γ, Measurable (fac x ρ γ) := fun γ =>
      (((measurable_obs x ρ).add_const _).const_mul _).neg.exp
    refine critical_neg (δ := ρ * (d / 4)) (c := fac x ρ) (c₀ := fac x ρ 2) (P := tiltW x ρ lam)
      (H := half) hC flat_line measurable_half.aemeasurable
      (S03S2.edge_mono half_loc (hac.map measurable_half)) (by positivity) (by nlinarith)
      (subset_univ _) hγ₀ hq (fun γ => (hm γ).aemeasurable) (fun _ _ => Real.exp_pos _)
      (fun _ => Real.exp_pos _) (fun h => ?_) fun γ hγ => ?_
    · have hQ : ContinuousAt MoT.Q 2 := by
        unfold MoT.Q QuantumZipper.Qc
        fun_prop (disch := norm_num)
      have : ContinuousAt (fun γ => fac x ρ γ h) 2 := by
        unfold fac
        fun_prop
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    · have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
      refine le_trans (lintegral_mono_ae ?_) (hb γ hγ ρ x lam (a + d / 4) (b - d / 4) hρ hρ1 hx hlam
        (by linarith) (by linarith) (by linarith))
      filter_upwards [hac.ae_le (fac_mass hγ' hρ x)] with h h1
      rw [← h1]
      refine neg_antitone hq (mul_le_mul_right (measure_mono fun t ht => ?_) _)
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hlt⟩
    simp only [initial_lt hlt]
    refine le_trans (lintegral_mono_ae ?_) (hb γ ⟨hγ.1, hlt⟩ ρ x lam a b hρ hρ1 hx hlam ha hbD
      (by linarith))
    filter_upwards [hac.ae_le (fac_mass hγ' hρ x)] with h h1
    rw [h1]

end CriticalFK.P93
