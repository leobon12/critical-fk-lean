import CriticalFK.P433Far

/-! P433, part M: a tagged field off the half-disk about the tag, against the field without the singularity of the tag. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24BRB
open MoT.S24N15A (farW mem_far far_le)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η a : ℝ}

/-- The part of the mean which is bounded above off the half-disk. -/
def wfar (η : ℝ) (z : ℂ) : ℝ := -(η * Real.log ‖z - (Real.exp 1 : ℝ)‖) + η * max (Real.log ‖z‖) 0 + η

theorem wfar_le (hη : η ∈ Ioo (0 : ℝ) 2) {z : ℂ} (hz : 1 ≤ ‖z - (Real.exp 1 : ℝ)‖) : wfar η z ≤ 6 := by
  have hE : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : 0 < ‖z - (Real.exp 1 : ℝ)‖ := one_pos.trans_le hz
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_two_lt_d9]
  have h1 : max (Real.log ‖z‖) 0 ≤ Real.log ‖z - (Real.exp 1 : ℝ)‖ + 2 := by
    refine max_le ?_ (by linarith [Real.log_nonneg hz])
    rcases eq_or_ne z 0 with rfl | hne
    · simp only [norm_zero, Real.log_zero]; linarith [Real.log_nonneg hz]
    have h2 : ‖z‖ ≤ 4 * ‖z - (Real.exp 1 : ℝ)‖ := by
      have := norm_add_le (z - (Real.exp 1 : ℝ)) ((Real.exp 1 : ℝ) : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le] at this
      linarith
    have h3 := Real.log_le_log (norm_pos_iff.2 hne) h2
    rw [Real.log_mul (by norm_num) h0.ne'] at h3
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hη.1.le
  unfold wfar
  nlinarith [hη.1, hη.2]

theorem cont_wfar : ContinuousOn (wfar η) (points farW ∪ onLine Jf) := by
  have h0 : ∀ z ∈ points farW ∪ onLine Jf, 1 < ‖z - (Real.exp 1 : ℝ)‖ ∧ z ≠ 0 := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact ⟨(mem_far.1 hz).2, half_nz (mem_far.1 hz).1⟩
    · refine ⟨?_, Complex.ofReal_ne_zero.2 hx.2⟩
      show 1 < ‖(x : ℂ) - (Real.exp 1 : ℝ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real]; exact hx.1
  have c1 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp 1 : ℝ)‖) (points farW ∪ onLine Jf) :=
    ContinuousOn.log (by fun_prop) fun z hz => (one_pos.trans (h0 z hz).1).ne'
  have c2 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points farW ∪ onLine Jf) :=
    ContinuousOn.log (by fun_prop) fun z hz => norm_ne_zero_iff.2 (h0 z hz).2
  exact ((continuousOn_const.mul c1).neg.add (continuousOn_const.mul (c2.sup continuousOn_const))).add continuousOn_const

/-- **Off the half-disk.** -/
theorem far_le_of (hη : η ∈ Ioo (0 : ℝ) 2) {k κ : HField} (H : Tg η k) (H1 : Sk03.EdgeGood η {0}ᶜ κ) (H2 : Sk03.AreaGood η κ)
    (e : restrictField farW k = restrictField farW κ + regular farW (wfar η)) :
    ln η k outR ≤ ENNReal.ofReal (Real.exp 6) * ln η κ univ ∧ ar η k outC ≤ ENNReal.ofReal (Real.exp 12) * ar η κ univ := by
  have cw := cont_wfar (η := η)
  have cn : ContinuousOn (fun z => -wfar η z) (points farW ∪ onLine Jf) := cw.neg
  have l1 := S03S2.loc_cont (cw.mono subset_union_left)
  have l2 : LocallyIntegrableOn (fun z => -wfar η z) (points farW) := S03S2.loc_cont (cn.mono subset_union_left)
  have b : ∀ {y : ℝ}, y ≤ 6 → ENNReal.ofReal (Real.exp (η / 2 * y)) ≤ ENNReal.ofReal (Real.exp 6) := fun h =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hη.1, hη.2]))
  have b' : ∀ {y : ℝ}, y ≤ 6 → ENNReal.ofReal (Real.exp (η * y)) ≤ ENNReal.ofReal (Real.exp 12) := fun h =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hη.1, hη.2]))
  constructor
  · have h1 := S03A2.edge_local far_le flat_far inter_subset_right ⟨H1.lim, H1.bands⟩
    have h2 := (S03A2.edge_event flat_far h1.1).weyl _ cw
    rw [← e, (far_len H.ok).1, h1.2, eL0] at h2
    rw [ln_lt hη, ln_lt hη, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    gcongr
    have e2 : qLen η k outR = (qLen η k).restrict nearTagᶜ univ := by
      rw [Measure.restrict_apply_univ]
      congr 1
      ext x
      show 1 ≤ |x - Real.exp 1| ↔ ¬ (Real.exp 1 - 1 < x ∧ x < Real.exp 1 + 1)
      rw [← not_lt, abs_lt]
      refine not_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [e2, h2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (setLIntegral_mono measurable_const fun x hx => b (wfar_le hη ?_)).trans ?_
    · rw [← Complex.ofReal_sub, Complex.norm_real]; exact (show 1 < |x - Real.exp 1| from hx.1).le
    · rw [setLIntegral_const]; gcongr; exact subset_univ _
  · have h1 := S03A4.area_restrict far_le H2.lim
    have h1' := S03A4.area_restrict far_le H.area.lim
    obtain ⟨g1, g2⟩ := S03A4.area_chart hη H.area (V := farW) (ψ := id)
      ⟨differentiableOn_id, injOn_id _, fun z hz => far_le hz⟩
    have eid : chg η farW id k = restrictField farW k := by
      rw [← S03S2.rest_chg η (U := hWin) (V := hWin) ⟨differentiableOn_id, injOn_id _, fun z hz => hz⟩ far_le, chg_id]
    rw [eid] at g1
    have h3 := S03A2M.area_add hη g1 (cn.mono subset_union_left)
    have e' : restrictField farW k + (regular farW fun z => -wfar η z) = restrictField farW κ := by
      rw [e, add_assoc, ← S03S2.reg_add l1 l2,
        show (fun z => wfar η z + -wfar η z) = fun _ => (0 : ℝ) from funext fun z => add_neg_cancel _, Lib.N25_2.regular_zero, add_zero]
    rw [e'] at h3
    have h4 := (S03A2M.area_add hη h3.1 (cw.mono subset_union_left)).2
    rw [← e] at h4
    rw [ar_lt hη H.area, ar_lt hη H2, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    gcongr
    have e2 : qArea η k outC ≤ qArea η (restrictField farW k) univ := by
      rw [h1'.2, Measure.restrict_apply_univ]
      refine (measure_mono (t := points farW ∪ (Metric.sphere ((Real.exp 1 : ℝ) : ℂ) 1 ∪ (points hWin)ᶜ)) fun z hz => ?_).trans
        ((measure_union_le _ _).trans (by rw [measure_union_null H.circ H.area.lim.1, add_zero]))
      by_cases hh : z ∈ points hWin
      · rcases eq_or_lt_of_le (show 1 ≤ ‖z - (Real.exp 1 : ℝ)‖ from hz) with h | h
        · exact Or.inr (Or.inl (by rw [mem_sphere_iff_norm]; exact h.symm))
        · exact Or.inl (mem_far.2 ⟨hh, h⟩)
      · exact Or.inr (Or.inr hh)
    refine e2.trans ?_
    rw [h4, h1.2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (setLIntegral_mono measurable_const fun z hz => b' (wfar_le hη (mem_far.1 hz).2.le)).trans ?_
    rw [setLIntegral_const]; gcongr; exact subset_univ _

end CriticalFK.P433
