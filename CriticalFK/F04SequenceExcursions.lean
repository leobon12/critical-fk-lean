import CriticalFK.F04StoppedExcursions
import CriticalFK.F04SequenceSupport

/-! # Uniform excursion bounds for the compatible sequence. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def sequenceExcursionEvent (z : ℝ × ℝ) (n m : ℕ) (M : ℝ≥0) (ε : ℝ) :
    Set (ℕ → StoppedPath) :=
  {v | (v n).1 ≤ M ∧ Excursion z ε (v n).1 (v m).1 (v m).2}

lemma measurable_sequenceExcursionEvent (z : ℝ × ℝ) (n m : ℕ) (M : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε) : MeasurableSet (sequenceExcursionEvent z n m M ε) := by
  have hn : Measurable (fun v : ℕ → StoppedPath => v n) := measurable_pi_apply n
  have hm : Measurable (fun v : ℕ → StoppedPath => v m) := measurable_pi_apply m
  exact (measurableSet_le hn.fst measurable_const).inter
    (measurableSet_excursion z hε hn.fst hm.fst hm.snd)

lemma Compatible.restrict_of_le {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n))
    {n m : ℕ} (hnm : n ≤ m) : levelRestriction z (N + n) (v m) = v n := by
  rcases lt_or_eq_of_le hnm with hlt | rfl
  · exact hv.restrict hlt
  · exact (hs n).self_restriction

theorem sequenceExcursion_probability_le {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, Compatible z N v) {n m : ℕ} (hnm : n ≤ m)
    (M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Q (sequenceExcursionEvent z n m M ε) ≤
      ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) * P (positiveExitEvent z (N + n) M) := by
  have he : sequenceExcursionEvent z n m M ε =ᵐ[Q]
      (fun v => v m) ⁻¹' stoppedExcursionEvent z (N + n) M ε := by
    filter_upwards [hc, sequence_supported hP hz hmarg] with v hv hs
    simp only [sequenceExcursionEvent, mem_setOf_eq, mem_preimage, stoppedExcursionEvent,
      hv.restrict_of_le hs hnm, (hs n).terminal, true_and]
  rw [measure_congr he, ← Measure.map_apply (measurable_pi_apply m)
    (measurable_stoppedExcursionEvent hP z (N + n) M hε.le), hmarg m]
  exact stoppedExcursion_probability_le hP (coreBox_mono (Nat.le_add_right N n) hz)
    (Nat.add_le_add_left hnm N) M hε

lemma Compatible.excursion_mono {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) {ε : ℝ} {n m k : ℕ} (hmk : m ≤ k)
    (he : Excursion z ε (v n).1 (v m).1 (v m).2) :
    Excursion z ε (v n).1 (v k).1 (v k).2 := by
  obtain ⟨t, hnt, htm, ht⟩ := he
  refine ⟨t, hnt, htm.trans_le (hv.times_mono hmk), ?_⟩
  simpa only [pathPerimeter, hv.values_eq hmk htm.le] using ht

lemma measure_iUnion_le_of_ae_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} (hc : ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → ω ∈ E m → ω ∈ E n)
    {C : ℝ≥0∞} (hb : ∀ n, μ (E n) ≤ C) : μ (⋃ n, E n) ≤ C := by
  rw [measure_iUnion_eq_iSup_accumulate]
  apply iSup_le
  intro n
  apply le_trans (measure_mono_ae _) (hb n)
  filter_upwards [hc] with ω hω
  simp only [accumulate, mem_iUnion]
  rintro ⟨m, hmn, hm⟩
  exact hω m n hmn hm

theorem sequence_tail_probability_le {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, Compatible z N v) (n : ℕ) (M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Q (⋃ m, sequenceExcursionEvent z n (max n m) M ε) ≤
      ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) * P (positiveExitEvent z (N + n) M) := by
  apply measure_iUnion_le_of_ae_mono _
    (fun m => sequenceExcursion_probability_le hP hz hmarg hc (le_max_left n m) M hε)
  filter_upwards [hc] with v hv
  intro m k hmk he
  exact ⟨he.1, hv.excursion_mono (max_le_max_left n hmk) he.2⟩

#print axioms sequence_tail_probability_le

end CriticalFK.F04.Localization
