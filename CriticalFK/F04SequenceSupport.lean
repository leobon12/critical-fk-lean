import CriticalFK.F04SequenceCompatibility
import CriticalFK.F04RawExhaustion
import ThickPoints.HaZero

/-! # Almost-sure support of the compatible local laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

structure LocalSupported (z : ℝ × ℝ) (n : ℕ) (v : StoppedPath) : Prop where
  time_le : v.1 ≤ (n : ℝ≥0) + 1
  initial : v.2.val 0 = 0
  frozen : ∀ t, v.2.val t = v.2.val (min t v.1)
  before : ∀ t < v.1, z + v.2.val t ∈ coreBox n
  terminal : z + v.2.val v.1 ∈ positiveQuadrant
  self_restriction : levelRestriction z n v = v
  exits : v.1 < (n : ℝ≥0) + 1 → z + v.2.val v.1 ∉
    Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ
      Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)

lemma levelLaw_supported {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {n : ℕ} (hz : z ∈ coreBox n) :
    ∀ᵐ v ∂levelLaw P z n, LocalSupported z n v := by
  let μ := localLaw P z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)
  letI : IsProbabilityMeasure μ := localLaw_probability hP (by positivity) hz _
  have h0 : ∀ᵐ w ∂μ, w.val 0 = 0 := by
    apply (localLaw_absolutelyContinuous P z _ _ _).ae_le
    filter_upwards [hP.2.1.zero, hP.2.2.1.zero] with w hL hR
    exact Prod.ext hL hR
  change ∀ᵐ v ∂μ.map (stoppedSample (exitLevel z n)), LocalSupported z n v
  apply ThickPoints.Ha.ae_map_of_ae
    (measurable_stoppedSample (measurable_boxExit (Markov.raw_increment_filtration hP) z _ _ _))
  filter_upwards [h0, localLaw_terminal_positive hP z (1 / ((n : ℝ) + 2))
    ((n : ℝ) + 2) ((n : ℝ≥0) + 1)] with w h0 hp
  constructor
  · exact boxExit_le z _ _ _ w
  · simpa only [stoppedSample, stopPath_apply, zero_min] using h0
  · intro t
    simp only [stoppedSample, stopPath_apply, min_assoc, min_self]
  · intro t ht
    change t < exitLevel z n w at ht
    change z + w.val (min t (exitLevel z n w)) ∈ coreBox n
    rw [min_eq_left ht.le]
    exact boxExit_before z _ _ _ w ht
  · simpa only [stoppedSample, stopPath_apply, min_self] using hp
  · exact restrictStopped_sample z _ _ _ (fun _ => le_rfl) w
  · intro ht
    simpa only [stoppedSample, stopPath_apply, min_self] using boxExit_not_mem_openBox z _ _ _ w ht

theorem sequence_supported {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n)) :
    ∀ᵐ v ∂Q, ∀ n, LocalSupported z (N + n) (v n) := by
  apply ae_all_iff.mpr
  intro n
  apply ae_of_ae_map (measurable_pi_apply n).aemeasurable
  rw [hmarg n]
  exact levelLaw_supported hP (coreBox_mono (Nat.le_add_right N n) hz)

lemma LocalSupported.positive {z : ℝ × ℝ} {n : ℕ} {v : StoppedPath}
    (hv : LocalSupported z n v) {t : ℝ≥0} (ht : t ≤ v.1) :
    z + v.2.val t ∈ positiveQuadrant := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hb := hv.before t hlt
    exact ⟨lt_of_lt_of_le (by positivity) hb.1.1, lt_of_lt_of_le (by positivity) hb.2.1⟩
  · exact hv.terminal

#print axioms ThickPoints.Ha.ae_map_of_ae
#print axioms sequence_supported

end CriticalFK.F04.Localization
