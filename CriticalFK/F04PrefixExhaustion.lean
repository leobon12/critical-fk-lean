import CriticalFK.F04LocalPrefix
import CriticalFK.F04RawExhaustion

/-! # Increasing localized densities give the exact killed density. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

lemma prefixRead_stopPath_of_le (z : ℝ × ℝ) {t ρ : ℝ≥0} (ht : t ≤ ρ) (w : CadlagPath) :
    prefixRead z t (stopPath ρ w) = prefixRead z t w := by
  funext s
  simp only [prefixRead, stoppedPrefix, translatedPath, stopPath_apply,
    min_eq_left ((min_le_right s t).trans ht)]

theorem levelLaw_prefix_event {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {n : ℕ} (hz : z ∈ coreBox n) (t : ℝ≥0)
    {B : Set CoordinatePath} (hB : MeasurableSet B) :
    levelLaw P z n {v | t < v.1 ∧ prefixRead z t v.2 ∈ B} =
      ∫⁻ w in prefixRead z t ⁻¹' B, finiteSurvivingDensity z n t w ∂P := by
  have hB' : MeasurableSet {v : StoppedPath | t < v.1 ∧ prefixRead z t v.2 ∈ B} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (((measurable_prefixRead z t).comp measurable_snd) hB)
  rw [levelLaw, stoppedLocalLaw, Measure.map_apply
    (measurable_stoppedSample (measurable_boxExit (Markov.raw_increment_filtration hP) z _ _ _)) hB']
  have he : stoppedSample (boxExit z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)) ⁻¹'
      {v | t < v.1 ∧ prefixRead z t v.2 ∈ B} =
      {w | t < exitLevel z n w} ∩ prefixRead z t ⁻¹' B := by
    ext w
    change (t < exitLevel z n w ∧ prefixRead z t (stopPath (exitLevel z n w) w) ∈ B) ↔ _
    by_cases hw : t < exitLevel z n w
    · simp only [prefixRead_stopPath_of_le z hw.le, mem_inter_iff, mem_setOf_eq, mem_preimage]
    · simp [hw]
  rw [he, localLaw_prefix_event hP hz t hB, withDensity_apply _ ((measurable_prefixRead z t) hB)]

lemma finiteSurvivingDensity_mono (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) :
    Monotone (fun n => finiteSurvivingDensity z n t w) := by
  intro m n hmn
  by_cases hm : t < exitLevel z m w
  · simp only [finiteSurvivingDensity, if_pos hm,
      if_pos (hm.trans_le (exitLevel_mono z hmn w)), le_refl]
  · simp only [finiteSurvivingDensity, if_neg hm]
    exact bot_le

lemma initial_h_inverse {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    (killedPower 2 z)⁻¹ = (z.1 + z.2) ^ 2 := by
  simp only [killedPower, if_pos hz, inv_inv]

theorem raw_iSup_finiteSurvivingDensity {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (N : ℕ) (t : ℝ≥0) :
    (fun w => ⨆ n, finiteSurvivingDensity z (N + n) t w) =ᵐ[P] survivingDensity z t := by
  filter_upwards [raw_local_survival_exhaustion hP hz] with w hw
  by_cases ht : (t : ℝ≥0∞) < quadrantExit (translatedPath z w)
  · obtain ⟨m, hm⟩ := (hw t).mp ht
    have hm' : t < exitLevel z (N + m) w :=
      hm.trans_le (exitLevel_mono z (Nat.le_add_left m N) w)
    simp only [survivingDensity, if_pos ht]
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : t < exitLevel z (N + n) w
      · simp only [finiteSurvivingDensity, if_pos hn]
        rw [initial_h_inverse hz]
        simp only [killedPower_two, translatedPath, le_refl]
      · simp only [finiteSurvivingDensity, if_neg hn, zero_le]
    · apply le_iSup_of_le m
      simp only [finiteSurvivingDensity, if_pos hm']
      rw [initial_h_inverse hz]
      simp only [killedPower_two, translatedPath, le_refl]
  · have hn (n : ℕ) : ¬ t < exitLevel z (N + n) w := by
      intro hn
      exact ht ((hw t).mpr ⟨N + n, hn⟩)
    simp only [survivingDensity, if_neg ht, finiteSurvivingDensity, if_neg (hn _), iSup_const]

#print axioms levelLaw_prefix_event
#print axioms raw_iSup_finiteSurvivingDensity

end CriticalFK.F04.Localization
