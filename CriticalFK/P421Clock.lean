import CriticalFK.P421Scale
import CriticalFK.P162Clock

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P421

def clockThreshold : ℝ := max 2 (Real.exp (1/scaleConstant))

lemma clockThreshold_two : 2 ≤ clockThreshold := le_max_left _ _

lemma scale_above_time {T : ℝ} (hT : clockThreshold ≤ T) : T ≤ scale T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (clockThreshold_two.trans hT)
  exact scale_ge_self hT0.le ((Real.le_log_iff_exp_le hT0).mpr
    ((le_max_right _ _).trans hT))

lemma scale_above_one {T : ℝ} (hT : clockThreshold ≤ T) : 1 < scale T :=
  (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (clockThreshold_two.trans hT)).trans_le
    (scale_above_time hT)

lemma peelingTime_scale_eq (T : ℝ) :
    F05.peelingTime (scale T) = T*Real.log T/Real.log (scale T) := by
  unfold F05.peelingTime
  rw [show scale T = (2/Real.pi^2)*T*Real.log T from rfl]
  field_simp
  <;> ring

lemma peelingTime_scale_bounds {T : ℝ} (hT : clockThreshold ≤ T) :
    T/2 ≤ F05.peelingTime (scale T) ∧ F05.peelingTime (scale T) ≤ T := by
  have hT2 := clockThreshold_two.trans hT
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hP := scale_above_one hT
  have hpLog := Real.log_pos hP
  have hl1 := Real.log_le_log hT0 (scale_above_time hT)
  have hl2 := log_scale_le hT1
  rw [peelingTime_scale_eq]
  constructor
  · rw [le_div_iff₀ hpLog]
    nlinarith [mul_le_mul_of_nonneg_left hl2 hT0.le]
  · rw [div_le_iff₀ hpLog]
    exact mul_le_mul_of_nonneg_left hl1 hT0.le

lemma mesh_scale_bounds {T : ℝ} (hT : clockThreshold ≤ T) :
    1/T ≤ (P162.mesh (scale T) : ℝ) ∧ (P162.mesh (scale T) : ℝ) ≤ 2/T := by
  rw [P162.mesh_coe (scale_above_one hT)]
  have hclock := peelingTime_scale_bounds hT
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (clockThreshold_two.trans hT)
  have hp := P33.peelingTime_pos (scale_above_one hT)
  constructor
  · exact one_div_le_one_div_of_le hp hclock.2
  · rw [div_le_div_iff₀ hp hT0]
    linarith [hclock.1]

lemma scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop clockThreshold] with T hT
  exact scale_above_time hT

lemma floor_time_le {T : ℝ} (hT : clockThreshold ≤ T) (t : ℝ≥0) :
    (⌊t / P162.mesh (scale T)⌋₊ : ℝ) ≤ (t : ℝ)*T := by
  have hfloor : (⌊t / P162.mesh (scale T)⌋₊ : ℝ) ≤ (t : ℝ) / P162.mesh (scale T) := by
    exact_mod_cast Nat.floor_le (show (0:ℝ≥0) ≤ t / P162.mesh (scale T) from zero_le)
  refine hfloor.trans ?_
  rw [P162.div_mesh (scale_above_one hT)]
  nlinarith [mul_le_mul_of_nonneg_right (peelingTime_scale_bounds hT).2 t.coe_nonneg]

end CriticalFK.P421
