import CriticalFK.P574Facts

/-! Normalization used by the level-averaged record comparison. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P577
open I01

theorem geometricRun_probability : IsProbabilityMeasure geometricRun := by
  constructor
  simp only [geometricRun, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  simp_rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [ENNReal.tsum_geometric_add_one, ENNReal.ofReal_div_of_pos]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem chunkLaw_probability (n : ℕ) (a : ℤ) : IsProbabilityMeasure (chunkLaw n a) := by
  have := geometricRun_probability
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    (by infer_instance)

theorem referenceRecord_probability (e : PassageCase) (r P : ℝ) :
    IsProbabilityMeasure (referenceRecord e r P) := by
  have hb : ∀ j, IsProbabilityMeasure ((referenceFactors e r P).block j) := by
    intro j
    have : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        P397.markedContent_probability
    have h : ∀ a n, IsProbabilityMeasure (S20.blockLaw (S20.retainedMoveLaw plainMove) a n) :=
      fun a n => (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).2 (by infer_instance)
    fin_cases j <;> exact h _ _
  have ho : ∀ j, IsProbabilityMeasure ((referenceFactors e r P).offset j) := by
    intro j
    change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · exact P395.uniformOn_prob ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    · infer_instance
  have hs : IsProbabilityMeasure (referenceFactors e r P).seam := by
    change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ))
      have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (seamNear e P)
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        (by infer_instance)
    · infer_instance
  have ht : IsProbabilityMeasure (referenceFactors e r P).tags := by
    change IsProbabilityMeasure (Measure.dirac e.tags); infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    (by infer_instance)

theorem actual_lift_probability {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n) := by
  have hm := P574.helper_marginal c.moment (s n).p
  have hpos : helperLaw c.moment (s n).p
      (S20.liftEvent c (helperExperiment c buffers s interval) n) ≠ 0 := by
    have h := hf n
    rw [← hm, Measure.map_apply (measurable_of_countable _) .of_discrete] at h
    exact ne_of_gt ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le h)
  apply P395.lift_prob (.of_discrete) (fun _ => .of_discrete) _ hpos
  intro x hx
  apply Finset.card_pos.1
  have hh : (0 : ℝ) < (mainBad c buffers (s n) (interval n) x.main).card :=
    (Real.exp_pos _).trans hx
  exact_mod_cast hh

theorem liftedRecords_le_one {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (hf : PersistentFailure c buffers s interval) (e : PassageCase) (a : Fin c.moment)
    (n : ℕ) (i : ℤ) : liftedRecords c buffers s interval e a n i univ ≤ 1 := by
  have := actual_lift_probability hf n
  rw [liftedRecords, Measure.map_apply (measurable_of_countable _) .univ, preimage_univ,
    Measure.restrict_apply_univ]
  exact prob_le_one

end CriticalFK.P577
