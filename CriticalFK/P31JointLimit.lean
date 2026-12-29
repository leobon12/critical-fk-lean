import CriticalFK.P31UniformLimit
import CriticalFK.P31VectorPath

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma two_coordinate_uniform_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Fin 2 → Ω → ℝ≥0 → ℝ} {Y : Fin 2 → Ω → ℝ≥0 → ℝ}
    (T : ℝ≥0) (u : ℝ)
    (h : ∀ i, Tendsto (fun n => P {ω | ∃ t ≤ T, u < |X n i ω t - Y i ω t|})
      atTop (𝓝 0)) :
    Tendsto (fun n => P {ω | ∃ i : Fin 2, ∃ t ≤ T, u < |X n i ω t - Y i ω t|})
      atTop (𝓝 0) := by
  have he n : {ω | ∃ i : Fin 2, ∃ t ≤ T, u < |X n i ω t - Y i ω t|} =
      {ω | ∃ t ≤ T, u < |X n 0 ω t - Y 0 ω t|} ∪
      {ω | ∃ t ≤ T, u < |X n 1 ω t - Y 1 ω t|} := by
    ext ω
    simp only [mem_setOf_eq, Fin.exists_fin_two, mem_union]
  have hh := (h 0).add (h 1)
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
  intro n
  dsimp only
  rw [he]
  exact measure_union_le _ _

theorem j1_limit_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → GMCTilings.CadlagPath 2} {Y : Ω → GMCTilings.CadlagPath 2}
    (h : ∀ T : ℝ≥0, ∀ u : ℝ, 0 < u →
      Tendsto (fun n => P {ω | ∃ i : Fin 2, ∃ t ≤ T,
        u < |X n ω t i - Y ω t i|}) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop Y := by
  intro ε hε
  have hs : Tendsto (fun k => ENNReal.ofReal (2 * cutoff k) + (2 : ℝ≥0∞)⁻¹ ^ k)
      atTop (𝓝 0) := by
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (cutoff_tendsto.const_mul 2)
    have h2 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
    simpa only [mul_zero, ENNReal.ofReal_zero, zero_add, Function.comp_def] using h1.add h2
  obtain ⟨k, hk⟩ := (hs.eventually (gt_mem_nhds hε)).exists
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (k : ℝ≥0) (cutoff k) (cutoff_pos k)) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra hn
  simp only [mem_setOf_eq, not_exists, not_and, not_lt] at hn
  have hb := vector_edist_bound (cutoff_pos k).le (fun t ht i => hn i t ht)
  exact not_lt_of_ge hω (hb.trans_lt hk)

theorem weak_limit_of_inMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → GMCTilings.CadlagPath 2}
    {Y : Ω → GMCTilings.CadlagPath 2} (hX : ∀ n, Measurable (X n))
    (h : TendstoInMeasure P X atTop Y)
    {F : GMCTilings.CadlagPath 2 → ℝ} (hF : Continuous F)
    (hb : Bornology.IsBounded (range F)) :
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P) atTop (𝓝 (∫ ω, F (Y ω) ∂P)) := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le (s := range F)).mp hb
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (h.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hF.measurable.comp (hX (ns (ms n)))).aestronglyMeasurable)
    (integrable_const C) (fun n => Eventually.of_forall fun ω => hC _ ⟨_, rfl⟩) ?_⟩
  filter_upwards [hms] with ω hω
  exact (hF.tendsto (Y ω)).comp hω

end CriticalFK.P31
