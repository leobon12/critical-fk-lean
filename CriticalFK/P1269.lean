import CriticalFK.P1269Tau
import CriticalFK.P653Plan

/-! P1269: occupation cost away from the endpoints (`P653.Gap1`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1269
open S07 F04 P653

/-- The mean of `θ (1-θ)` over a window outside both endpoint classes. -/
lemma mean_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h1 : 1 / 8 < b)
    (h2 : a < 7 / 8) : 1 / 32 ≤ (a + b) / 2 - (a ^ 2 + a * b + b ^ 2) / 3 := by
  nlinarith [mul_nonneg ha (sub_nonneg.2 hb), mul_nonneg ha (sub_nonneg.2 hab.le),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hab.le), mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h1.le),
    mul_nonneg ha (sub_nonneg.2 h2.le)]

lemma window_integral (k : ℝ) {a b : ℝ} (hab : a < b) :
    ∫ θ in Ioo a b, k * (θ * (1 - θ)) =
      k * ((b - a) * ((a + b) / 2 - (a ^ 2 + a * b + b ^ 2) / 3)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const_mul]
  congr 1
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (x * (1 - x)) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
    refine this.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => x * (1 - x)).intervalIntegrable _ _)]
  ring

lemma windowCost_eq (p : ℝ) (w : Window) :
    windowCost p w = (volume (Ioo w.1 w.2))⁻¹ * ∫⁻ θ in Ioo w.1 w.2, tau p θ := by
  rw [windowCost, windowLaw, lintegral_smul_measure, smul_eq_mul]

lemma windowCost_lower {p k : ℝ} (hk : 0 < k)
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (k * (θ * (1 - θ))) ≤ tau p θ)
    {w : Window} (hw : ValidWindow w) (he : ¬ AtEnd w) :
    ENNReal.ofReal (k / 32) ≤ windowCost p w := by
  obtain ⟨a, b⟩ := w
  obtain ⟨ha, hab, hb⟩ := hw
  simp only [AtEnd, not_or, not_le] at ha hab hb he
  have hm := mean_bound ha hab hb he.1 (by linarith [he.2])
  have hba : 0 < b - a := sub_pos.2 hab
  rw [windowCost_eq]
  have hv : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have hI : ENNReal.ofReal (b - a) * ENNReal.ofReal (k / 32) ≤ ∫⁻ θ in Ioo a b, tau p θ := by
    calc _ ≤ ENNReal.ofReal (∫ θ in Ioo a b, k * (θ * (1 - θ))) := by
          rw [← ENNReal.ofReal_mul hba.le, window_integral k hab]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hm (mul_pos hk hba).le
          linarith
      _ = ∫⁻ θ in Ioo a b, ENNReal.ofReal (k * (θ * (1 - θ))) := by
          refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
          · exact ((by fun_prop : Continuous fun x : ℝ => k * (x * (1 - x))).integrableOn_Icc
              (a := a) (b := b)).mono_set Ioo_subset_Icc_self
          · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => ?_)
            have h1 : 0 < θ := ha.trans_lt hθ.1
            have h2 : 0 < 1 - θ := sub_pos.2 (hθ.2.trans_le hb)
            change 0 ≤ k * (θ * (1 - θ))
            positivity
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun θ hθ =>
          h θ ⟨ha.trans_lt hθ.1, hθ.2.trans_le hb⟩
  change _ ≤ (volume (Ioo a b))⁻¹ * ∫⁻ θ in Ioo a b, tau p θ
  have h0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 hba).ne'
  rw [hv]
  calc ENNReal.ofReal (k / 32) =
        (ENNReal.ofReal (b - a))⁻¹ * (ENNReal.ofReal (b - a) * ENNReal.ofReal (k / 32)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr

theorem whole_window_lt_top (h : L5_1) {p : ℝ} (h1 : 1 < p) (h2 : p < 2)
    (hc : 0 < contractionDrift p) : windowCost p (0, 1) < ⊤ := by
  have hc0 : ENNReal.ofReal (contractionDrift p) ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hb : ∀ θ ∈ Ioo (0 : ℝ) 1, tau p θ ≤ (ENNReal.ofReal (contractionDrift p))⁻¹ := by
    intro θ hθ
    have := le_add_self.trans (one_cell h h1 h2 hc hθ).2
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact this
  rw [windowCost_eq]
  change (volume (Ioo (0 : ℝ) 1))⁻¹ * ∫⁻ θ in Ioo (0 : ℝ) 1, tau p θ < ⊤
  refine lt_of_le_of_lt (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hb) _) ?_
  simpa using ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hc)

/-- The first gap of the plan of P653. -/
theorem Gap1_of : CriticalFK.P653.Gap1 := by
  intro h p h1 h2 hc
  obtain ⟨k, hk, hl⟩ := tau_lower h h1 h2
  have hη : 0 < ENNReal.ofReal (k / 32) := ENNReal.ofReal_pos.2 (by positivity)
  have hw := fun w hv he => windowCost_lower hk hl (w := w) hv he
  refine ⟨ENNReal.ofReal (k / 32), hη, ENNReal.ofReal_lt_top, ?_,
    whole_window_lt_top h h1 h2 hc, hw⟩
  refine hη.trans_le (hw (0, 1) ⟨le_rfl, one_pos, le_rfl⟩ ?_)
  simp only [AtEnd, not_or, not_le]
  norm_num

end CriticalFK.P1269
#print axioms CriticalFK.P1269.Gap1_of
