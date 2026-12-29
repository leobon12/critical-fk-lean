import CriticalFK.P163RecordsToPaths
import CriticalFK.P163Lift
import CriticalFK.P163ValidWords
import CriticalFK.F04StandardBorel

/-! One exact source-law coupling for all compact-prefix records. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08
attribute [local instance] vectorMetric

theorem path_coupling (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z) :
    ∃ Q : Measure ((ℕ → PeelingSequence) × S07.CornerPath), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun x => x.1 n) = peelingSequenceLaw (b n)) ∧
      Q.map Prod.snd = S07.cornerLaw z ∧
      ∀ᵐ x ∂Q, S07.CornerRegular x.2 ∧
        Tendsto (fun n => peelingRecord (P n) (b n) (x.1 n)) atTop (𝓝 (cornerRecord x.2)) ∧
        PreterminalJ1 (fun n => sequencePath (P n) (b n) (x.1 n)) x.2 ∧
        ∀ n i, (x.1 n i).isSome → ∃ c, beforeLengths (b n) (x.1 n) i = some c := by
  have := countable_step
  have : Nonempty S07.CornerPath := ⟨emptyCorner⟩
  have hp : ∀ n, IsProbabilityMeasure (peelingSequenceLaw (b n)) :=
    fun n => (h4.2.2.1 (b n)).1
  let := hp
  have hz : z ∈ F04.positiveQuadrant := ⟨hs.2.2.1, hs.2.2.2.1⟩
  have := (h3.2 z hz).1.1
  obtain ⟨Q, hQ, hW, hV, hc⟩ := couple_observations
    (fun n => peelingSequenceLaw (b n)) (S07.cornerLaw z)
    (fun n => peelingRecord (P n) (b n)) cornerRecord
    (fun n => measurable_peelingRecord _ _) measurable_cornerRecord
    (record_weak h1 h2 h3 h4 hs)
  have hr : ∀ᵐ x ∂Q, S07.CornerRegular x.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [hV]
    exact (h3.2 z hz).2.1
  have hv : ∀ᵐ x ∂Q, ∀ n i, (x.1 n i).isSome →
      ∃ c, beforeLengths (b n) (x.1 n) i = some c := by
    apply ae_all_iff.mpr
    intro n
    apply ae_of_ae_map (f := fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n)
      (p := fun w => ∀ i, (w i).isSome → ∃ c, beforeLengths (b n) w i = some c)
      ((measurable_pi_apply n).comp measurable_fst).aemeasurable
    rw [hW n]
    exact sequence_valid h4 (b n)
  refine ⟨Q, hQ, hW, hV, ?_⟩
  filter_upwards [hc, hr, hv] with x hx hr hv
  exact ⟨hr, hx, preterminal_of_records hr hx, hv⟩

#print axioms path_coupling
end CriticalFK.P163
