import CriticalFK.F04PrefixExhaustion
import CriticalFK.F04GluedCoordinates
import CriticalFK.F04SequenceExcursions

/-! # Exact surviving-prefix probabilities for the glued coordinates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem sequence_prefix_event {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, Compatible z N v) (t : ℝ≥0)
    {B : Set CoordinatePath} (hB : MeasurableSet B) :
    Q {v | (t : ℝ≥0∞) < sequenceLifetime v ∧ stoppedPrefix t (gluedCoordinates z v) ∈ B} =
      (P.withDensity (survivingDensity z t)) (prefixRead z t ⁻¹' B) := by
  let E : ℕ → Set (ℕ → StoppedPath) := fun n =>
    {v | t < (v n).1 ∧ stoppedPrefix t (gluedCoordinates z v) ∈ B}
  have hE (n : ℕ) : Q (E n) =
      ∫⁻ w in prefixRead z t ⁻¹' B, finiteSurvivingDensity z (N + n) t w ∂P := by
    have he : E n =ᵐ[Q] (fun v => v n) ⁻¹'
        {v : StoppedPath | t < v.1 ∧ prefixRead z t v.2 ∈ B} := by
      filter_upwards [hc] with v hv
      by_cases ht : t < (v n).1
      · simp only [E, mem_setOf_eq, mem_preimage, ht, true_and, hv.gluedCoordinates_prefix ht, prefixRead]
      · simp only [E, mem_setOf_eq, mem_preimage, ht, false_and]
    have hmB : MeasurableSet {v : StoppedPath | t < v.1 ∧ prefixRead z t v.2 ∈ B} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (((measurable_prefixRead z t).comp measurable_snd) hB)
    rw [measure_congr he, ← Measure.map_apply (measurable_pi_apply n) hmB, hmarg n]
    exact levelLaw_prefix_event hP (coreBox_mono (Nat.le_add_right N n) hz) t hB
  have hmono : ∀ᵐ v ∂Q, ∀ m n, m ≤ n → v ∈ E m → v ∈ E n := by
    filter_upwards [hc] with v hv
    intro m n hmn hm
    exact ⟨hm.1.trans_le (hv.times_mono hmn), hm.2⟩
  have hu : {v | (t : ℝ≥0∞) < sequenceLifetime v ∧ stoppedPrefix t (gluedCoordinates z v) ∈ B} =
      ⋃ n, E n := by
    ext v
    simp only [E, sequenceLifetime, mem_setOf_eq, mem_iUnion, lt_iSup_iff,
      ENNReal.coe_lt_coe, exists_and_right]
  have hmeasure : Q (⋃ n, E n) = ⨆ n, Q (E n) := by
    apply le_antisymm
    · exact measure_iUnion_le_of_ae_mono hmono (fun n => le_iSup (fun k => Q (E k)) n)
    · exact iSup_le fun n => measure_mono (subset_iUnion E n)
  rw [hu, hmeasure]
  simp only [hE]
  rw [← lintegral_iSup (fun n => measurable_finiteSurvivingDensity hP z (N + n) t)
    (fun m n hmn w => finiteSurvivingDensity_mono z t w (Nat.add_le_add_left hmn N)),
    withDensity_apply _ ((measurable_prefixRead z t) hB)]
  have hpos : z ∈ positiveQuadrant :=
    ⟨lt_of_lt_of_le (by positivity) hz.1.1, lt_of_lt_of_le (by positivity) hz.2.1⟩
  exact lintegral_congr_ae (ae_restrict_of_ae (raw_iSup_finiteSurvivingDensity hP hpos N t))

#print axioms sequence_prefix_event

end CriticalFK.F04.Localization
