import CriticalFK.P1401Count

/-! P1401: the last stage of the record costs a bounded amount: `CriticalFK.P577.Gap5`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P577

theorem Gap5_of : CriticalFK.P577.Gap5 := by
  intro c buffers s interval hb hs hf e a hv
  obtain ⟨c₀,hc₀,hlift⟩ := lift_cost hs hf
  obtain ⟨m,hm0,hm⟩ := spacing hs.1 hv
  obtain ⟨-,hlog⟩ := P574.log_ratio hs
  have hl0 : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le hlog
  set c₁ := (c.bMinus - c.aPlus) / Real.log c.shellRatio with hc₁
  have hc₁0 : 0 < c₁ := div_pos (sub_pos.mpr hs.1.2.2.1) hl0
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  refine ⟨ENNReal.ofReal (m * (2 * c₀ / c₁)),ENNReal.ofReal_lt_top,?_⟩
  filter_upwards [hlift, hN.eventually_ge_atTop (4/c₁), hs.2.2.1.eventually_ge_atTop 1]
    with n ⟨hne,h1⟩ h2 hp
  have hcard : c₁ * (s n).N / 2 ≤ ((S20.logLevels c (s n)).card : ℝ) ∧
      (1:ℝ) ≤ (S20.logLevels c (s n)).card := by
    have h6 := P574.levels_lower c (s n)
    rw [← hc₁] at h6
    have h7 : 4 ≤ c₁ * (s n).N := by
      have := (div_le_iff₀ hc₁0).mp h2; linarith
    constructor <;> linarith
  have hc0 : (0:ℝ) < (S20.logLevels c (s n)).card := by linarith [hcard.2]
  have hL : (S20.logLevels c (s n)).Nonempty := Finset.card_pos.1 (by exact_mod_cast hc0)
  have i1 := actual_lift_probability hf n
  refine (stage_bound hf e a n hL).trans (add_le_add le_rfl ?_)
  have h3 := (spaced_sum (S20.logLevels c (s n)) m hm0
    (cost (S20.liftedLaw c (helperExperiment c buffers s interval) n) (s n) e a) _
    fun k φ _ h => list_cost (interval := interval n) hp hne hv a k φ
      fun i j hij hj => hm (s n) _ _ (h i j hij hj)).trans (mul_le_mul_right h1 _)
  refine (ENNReal.div_le_div_right h3 _).trans ?_
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_natCast (S20.logLevels c (s n)).card, ← ENNReal.ofReal_div_of_pos hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_le_iff₀ hc0]
  have h8 : c₀ * (s n).N = 2 * c₀ / c₁ * (c₁ * (s n).N / 2) := by field_simp
  rw [h8]
  exact mul_le_mul_of_nonneg_left hcard.1 (by positivity)

end CriticalFK.P1401
