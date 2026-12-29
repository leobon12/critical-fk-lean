import CriticalFK.P38CompactThickenings
import CriticalFK.P38WeakCoupling
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A Cauchy sequence for the Levy--Prokhorov distance has a probability
limit on a complete separable metric space. This supplies existence from the
two-disk estimates, without a projective field construction. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal

namespace CriticalFK.P38

theorem cauchy_probability_tight {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X)
    (hc : CauchySeq (fun n => LevyProkhorov.ofMeasure (μ n))) :
    IsTightMeasureSet (range fun n => (μ n : Measure X)) := by
  apply isTightMeasureSet_of_compact_thickenings
  intro δ hδ ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (ENNReal.half_pos hε.ne')
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  let γ : ℝ := min δ (e : ℝ)
  have hγ : 0 < γ := lt_min hδ he'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc γ hγ
  have hclip : Tendsto (fun n : ℕ => μ (min n N)) atTop (𝓝 (μ N)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_right hn]
  obtain ⟨K, hK, hm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (tight_probability_sequence hclip) (e : ℝ≥0∞) (by exact_mod_cast he)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · have hm' := hm _ ⟨n, rfl⟩
    change (μ (min n N) : Measure X) Kᶜ ≤ (e : ℝ≥0∞) at hm'
    rw [min_eq_left hn] at hm'
    exact ((measure_mono (compl_subset_compl.2 (self_subset_cthickening K))).trans hm').trans
      (heε.le.trans ENNReal.half_le_self)
  · have hd : levyProkhorovEDist (μ n : Measure X) (μ N : Measure X) <
        ENNReal.ofReal γ := by
      apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _)
        ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal hγ.le]
      exact hN n (by omega) N le_rfl
    have hbound := left_measure_le_of_levyProkhorovEDist_lt hd
      (isClosed_cthickening (δ := δ) (E := K)).isOpen_compl.measurableSet
    rw [ENNReal.toReal_ofReal hγ.le] at hbound
    have hsub : thickening γ (cthickening δ K)ᶜ ⊆ Kᶜ := by
      intro x hx hxK
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
      apply hz
      apply thickening_subset_cthickening δ K
      apply mem_thickening_iff.2
      exact ⟨x, hxK, by rw [dist_comm]; exact hxz.trans_le (min_le_left _ _)⟩
    have hm' : (μ N : Measure X) Kᶜ ≤ (e : ℝ≥0∞) := by
      simpa only [min_self] using hm _ ⟨N, rfl⟩
    calc
      (μ n : Measure X) (cthickening δ K)ᶜ ≤
          (μ N : Measure X) (thickening γ (cthickening δ K)ᶜ) + ENNReal.ofReal γ := hbound
      _ ≤ (e : ℝ≥0∞) + (e : ℝ≥0∞) := add_le_add
        ((measure_mono hsub).trans hm')
        (by simpa only [ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_le_ofReal (min_le_right δ (e : ℝ)))
      _ ≤ ε / 2 + ε / 2 := add_le_add heε.le heε.le
      _ = ε := ENNReal.add_halves ε

theorem exists_probability_limit_of_cauchy {X : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → ProbabilityMeasure X)
    (hc : CauchySeq (fun n => LevyProkhorov.ofMeasure (μ n))) :
    ∃ ν : ProbabilityMeasure X, Tendsto μ atTop (𝓝 ν) := by
  obtain ⟨ν, φ, hφ, hν⟩ :=
    InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet μ
      (cauchy_probability_tight μ hc)
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have ht : Tendsto (fun n => e (μ n)) atTop (𝓝 (e ν)) :=
    tendsto_nhds_of_cauchySeq_of_subseq hc hφ.tendsto_atTop
      (e.continuous.continuousAt.tendsto.comp hν)
  exact ⟨ν, e.symm.continuous.continuousAt.tendsto.comp ht⟩

#print axioms exists_probability_limit_of_cauchy

end CriticalFK.P38
