import CriticalFK.P33LLT

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

def mesh (P : ℝ) : ℝ≥0 := Real.toNNReal (1 / F05.peelingTime P)
lemma mesh_pos {P : ℝ} (hP : 1 < P) : 0 < mesh P :=
  Real.toNNReal_pos.mpr (one_div_pos.mpr (P33.peelingTime_pos hP))
lemma mesh_coe {P : ℝ} (hP : 1 < P) : (mesh P : ℝ) = 1 / F05.peelingTime P :=
  Real.coe_toNNReal _ (le_of_lt (one_div_pos.mpr (P33.peelingTime_pos hP)))
lemma div_mesh {P : ℝ} (hP : 1 < P) (x : ℝ) : x / mesh P = F05.peelingTime P * x := by
  rw [mesh_coe hP, one_div, div_inv_eq_mul, mul_comm]
lemma mesh_tendsto {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    Tendsto (fun n => mesh (P n)) atTop (𝓝 0) := by
  simpa only [mesh, one_div, Function.comp_def, Pi.inv_apply, Real.toNNReal_zero] using (continuous_real_toNNReal.tendsto 0).comp
    (P33.tendsto_peelingTime.comp hP).inv_tendsto_atTop
lemma mesh_coe_tendsto {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    Tendsto (fun n => (mesh (P n) : ℝ)) atTop (𝓝 0) := by
  simpa using NNReal.tendsto_coe.mpr (mesh_tendsto hP)
lemma clock_div_scale : Tendsto (fun P : ℝ => F05.peelingTime P / P) atTop (𝓝 0) := by
  apply (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    (a := Real.pi ^ 2 / 2)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  unfold F05.peelingTime
  field_simp

end CriticalFK.P162
