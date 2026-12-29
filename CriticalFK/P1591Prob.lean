import CriticalFK.P1591Sum
import CriticalFK.P1591Markov
import CriticalFK.P1193Defs
import CriticalFK.P71Exponential

/-! P1591, part 4: the chance that the total area is above `c`, given the path and given the split. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04

instance area_prob : IsProbabilityMeasure P1193.areaLaw := by
  have := P71.exponential_probability
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The area is above `c`, given the path. -/
def prob (c : ℝ≥0∞) (v : CornerPath) : ℝ≥0∞ := chance P1193.areaLaw (wt v fun _ => True) c

theorem sum_measurable : Measurable fun p : CornerPath × (ℕ → ℝ≥0∞) => ∑' n, wt p.1 (fun _ => True) n * p.2 n := by
  refine Measurable.tsum fun n => ?_
  simp only [wt_all]
  exact (((P156.measurable_jumpSize n).comp measurable_fst).pow_const 2).ennreal_ofReal.mul ((measurable_pi_apply n).comp measurable_snd)

theorem prob_measurable (c : ℝ≥0∞) : Measurable (prob c) :=
  measurable_measure_prodMk_left (ν := Measure.infinitePi fun _ : ℕ => P1193.areaLaw) (measurableSet_lt measurable_const sum_measurable)

theorem prob_le (c : ℝ≥0∞) (v : CornerPath) : prob c v ≤ 1 := prob_le_one

/-- The area is above `c`, given the two sides. -/
def above (c : ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ v, prob c v ∂cornerLaw z

theorem above_measurable (c : ℝ≥0∞) : Measurable (above c) := (Measure.measurable_lintegral (prob_measurable c)).comp corner_measurable

/-- The area of a disk of length one is above `c`. -/
def one (c : ℝ≥0∞) : ℝ≥0∞ := P1193.areaLaw (Ioi c)

theorem one_measurable : Measurable one :=
  Antitone.measurable fun _ _ h => measure_mono (Ioi_subset_Ioi h)

theorem area_atom {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) : P1193.areaLaw {c} = 0 := by
  unfold P1193.areaLaw
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have hs : (fun u : ℝ => ENNReal.ofReal (1 / u)) ⁻¹' {c} ⊆ {1 / c.toReal} := by
    intro u hu
    have h2 : ENNReal.ofReal (1 / u) = c := hu
    have h3 : 0 < 1 / u := ENNReal.ofReal_pos.1 (h2 ▸ pos_iff_ne_zero.2 h0)
    change u = _
    rw [← h2, ENNReal.toReal_ofReal h3.le, one_div_one_div]
  refine measure_mono_null hs ?_
  exact (withDensity_absolutelyContinuous volume _) (measure_singleton _)

/-- The tail of a law is continuous where there is no atom. -/
theorem tail_tendsto {μ : Measure ℝ≥0∞} [IsFiniteMeasure μ] {x : ℕ → ℝ≥0∞} {y : ℝ≥0∞} (h : Tendsto x atTop (𝓝 y)) (hy : μ {y} = 0) :
    Tendsto (fun n => μ (Ioi (x n))) atTop (𝓝 (μ (Ioi y))) := by
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop measurableSet_Ioi (fun _ => measurableSet_Ioi) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy] with a ha
  rcases lt_trichotomy a y with h1 | h1 | h1
  · filter_upwards [h.eventually (lt_mem_nhds h1)] with n hn
    exact iff_of_false (not_lt.2 (le_of_lt hn)) (not_lt.2 h1.le)
  · exact absurd h1 ha
  · filter_upwards [h.eventually (gt_mem_nhds h1)] with n hn
    exact iff_of_true hn h1

theorem ext_tails {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → μ (Ioi c) = ν (Ioi c)) : μ = ν := by
  have h0 : μ (Ioi 0) = ν (Ioi 0) := by
    have e : Ioi (0 : ℝ≥0∞) = ⋃ n : ℕ, Ioi ((n : ℝ≥0∞) + 1)⁻¹ := by
      ext a
      simp only [mem_Ioi, mem_iUnion]
      refine ⟨fun ha => ?_, fun ⟨n, hn⟩ => zero_le.trans_lt hn⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt ha.ne'
      exact ⟨n, (ENNReal.inv_le_inv.2 le_self_add).trans_lt hn⟩
    have hm : Monotone fun n : ℕ => Ioi ((n : ℝ≥0∞) + 1)⁻¹ := fun a b hab =>
      Ioi_subset_Ioi (ENNReal.inv_le_inv.2 (add_le_add (by exact_mod_cast hab) le_rfl))
    rw [e, hm.measure_iUnion, hm.measure_iUnion]
    refine iSup_congr fun n => h _ (ENNReal.inv_ne_zero.2 (by finiteness)) (ENNReal.inv_ne_top.2 (by positivity))
  refine Measure.ext_of_Iic μ ν fun a => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  by_cases h1 : a = 0
  · rw [h1, h0]
  by_cases h2 : a = ⊤
  · rw [h2, Ioi_top]; simp
  · rw [h a h1 h2]

end CriticalFK.P1591
