import CriticalFK.P31CutoffConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma cutoff_scaled_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => cutoff n / a) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa only [zero_div] using cutoff_tendsto.div_const a,
    .of_forall fun n => div_pos (cutoff_pos n) ha⟩

lemma cutoff_point_in_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    {Y : Ω → Path} {N : Ω → Measure JumpSpace}
    (hmax : ExponentialMaximal P c r skew Y N)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ω => compensatedSum c r skew (N ω) (δ n) t)
      atTop (fun ω => eval (Y ω) t) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h := (cutoff_convergence_in_probability hc r skew hmax t (half_pos hε)).comp hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
  intro n
  apply measure_mono
  intro ω hω
  refine ⟨t, le_rfl, ?_⟩
  change ε ≤ |compensatedSum c r skew (N ω) (δ n) t - eval (Y ω) t| at hω
  rw [abs_sub_comm] at hω
  exact (half_lt_self hε).trans_le hω

lemma inMeasure_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure P f atTop g) (a : ℝ) :
    TendstoInMeasure P (fun n ω => a * f n ω) atTop (fun ω => a * g ω) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / (|a| + 1)) (by positivity)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_setOf_eq] at hω ⊢
  rw [← mul_sub, norm_mul, Real.norm_eq_abs] at hω
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (f n ω - g ω)]

end CriticalFK.P31
