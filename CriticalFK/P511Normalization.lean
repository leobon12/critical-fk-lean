import CriticalFK.P511PlanDefs

/-! Probability normalization and deterministic subsequence bookkeeping. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P511

lemma raw_lift_probability {c : S20.ScaleParameters} {E : Experiment}
    (h : S20.RawAdmissible c E) (n : ℕ) :
    IsProbabilityMeasure (S20.liftedLaw c E n) := by
  haveI := (h.2.1 n).1
  apply P395.lift_prob (MeasurableSet.of_discrete) (h.2.1 n).2.2
  · intro x hx
    exact Finset.card_pos.mp (by
      exact_mod_cast (Real.exp_pos _).trans hx)
  · exact ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (h.2.2.2.1 n))

lemma jointLaw_finite {c : S20.ScaleParameters} {E : Experiment}
    (h : S20.RawAdmissible c E) (n : ℕ) : IsFiniteMeasure (jointLaw c E n) := by
  haveI := raw_lift_probability h n
  unfold jointLaw S20.typicalLaw
  infer_instance

lemma jointLaw_eventually_probability {c : S20.ScaleParameters} {E : Experiment}
    (h : S20.RawAdmissible c E) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (jointLaw c E n) := by
  filter_upwards [logLevels_eventually_nonempty h.1] with n hn
  haveI := raw_lift_probability h n
  haveI := P395.uniformOn_prob hn
  haveI : IsProbabilityMeasure (S20.typicalLaw c E n) := by
    unfold S20.typicalLaw; infer_instance
  unfold jointLaw
  infer_instance

lemma admissible_comp {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (h : S20.AdmissibleSequence c s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    S20.AdmissibleSequence c (s ∘ φ) :=
  ⟨h.1, h.2.1.comp hφ.tendsto_atTop, h.2.2.1.comp hφ.tendsto_atTop,
    h.2.2.2.1.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually h.2.2.2.2⟩

lemma failure_comp {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (h : I01.PersistentFailure c buffers s interval) (φ : ℕ → ℕ) :
    I01.PersistentFailure c buffers (s ∘ φ) (interval ∘ φ) :=
  fun n => h (φ n)

end CriticalFK.P511
