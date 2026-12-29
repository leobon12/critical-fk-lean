import CriticalFK.F04LocalEnvelopes

/-! # Passing the compact cutoff generators to the killed powers. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup

lemma measurable_killedPower (k : ℕ) : Measurable (killedPower k) := by
  unfold killedPower
  exact Measurable.ite isOpen_positiveQuadrant.measurableSet
    (by fun_prop) measurable_const

lemma eventually_leftDifference_eq (k : ℕ) (z : ℝ × ℝ) (u : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      leftDifference (powerApprox k n) z u = leftDifference (killedPower k) z u := by
  filter_upwards [eventually_powerApprox_eq k (z.1 + u, z.2),
    eventually_powerApprox_eq k (z.1 - u, z.2), eventually_powerApprox_eq k z] with n hp hm h0
  simp only [leftDifference, secondDifference, hp, hm, h0]

lemma eventually_rightDifference_eq (k : ℕ) (z : ℝ × ℝ) (u : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      rightDifference (powerApprox k n) z u = rightDifference (killedPower k) z u := by
  filter_upwards [eventually_powerApprox_eq k (z.1, z.2 + u),
    eventually_powerApprox_eq k (z.1, z.2 - u), eventually_powerApprox_eq k z] with n hp hm h0
  simp only [rightDifference, secondDifference, hp, hm, h0]

theorem power_generator_local_domination (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      (∀ z ∈ Icc δ R ×ˢ Icc δ R, ∀ u : ℝ,
        |leftDifference (killedPower k) z u / (4 * u ^ 2)| ≤ envelope C K u ∧
        |rightDifference (killedPower k) z u / (4 * u ^ 2)| ≤ envelope C K u) ∧
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc δ R ×ˢ Icc δ R, ∀ u : ℝ,
        |leftDifference (powerApprox k n) z u / (4 * u ^ 2)| ≤ envelope C K u ∧
        |rightDifference (powerApprox k n) z u / (4 * u ^ 2)| ≤ envelope C K u := by
  obtain ⟨C, K, hC, hK, hn⟩ := powerApprox_uniform_envelope k hδ R
  refine ⟨C, K, hC, hK, ?_, hn⟩
  intro z hz u
  obtain ⟨n, hb, hL, hR⟩ := (hn.and
    ((eventually_leftDifference_eq k z u).and (eventually_rightDifference_eq k z u))).exists
  simpa only [hL, hR] using hb z hz u

theorem integrable_killed_quotients (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    Integrable (fun u => leftDifference (killedPower k) z u / (4 * u ^ 2)) ∧
    Integrable (fun u => rightDifference (killedPower k) z u / (4 * u ^ 2)) := by
  have hδ : 0 < min z.1 z.2 := lt_min hz.1 hz.2
  have hb : z ∈ Icc (min z.1 z.2) (max z.1 z.2) ×ˢ
      Icc (min z.1 z.2) (max z.1 z.2) :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
  obtain ⟨C, K, _, _, hB, _⟩ := power_generator_local_domination k hδ (max z.1 z.2)
  constructor
  · exact (integrable_envelope C K).mono'
      (measurable_left_quotient (measurable_killedPower k) z).aestronglyMeasurable
      (ae_of_all _ fun u => (hB z hb u).1)
  · exact (integrable_envelope C K).mono'
      (measurable_left_quotient ((measurable_killedPower k).comp measurable_swap)
        z.swap).aestronglyMeasurable (ae_of_all _ fun u => (hB z hb u).2)

theorem tendsto_powerApprox_generators (k : ℕ) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) :
    Tendsto (fun n => leftGenerator (powerApprox k n) z) atTop
      (𝓝 (leftGenerator (killedPower k) z)) ∧
    Tendsto (fun n => rightGenerator (powerApprox k n) z) atTop
      (𝓝 (rightGenerator (killedPower k) z)) := by
  have hδ : 0 < min z.1 z.2 := lt_min hz.1 hz.2
  have hb : z ∈ Icc (min z.1 z.2) (max z.1 z.2) ×ˢ
      Icc (min z.1 z.2) (max z.1 z.2) :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
  obtain ⟨C, K, _, _, hn⟩ := powerApprox_uniform_envelope k hδ (max z.1 z.2)
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence (envelope C K)
    · exact Eventually.of_forall fun n =>
        (measurable_left_quotient (powerApprox_contDiff k n).continuous.measurable z).aestronglyMeasurable
    · filter_upwards [hn] with n hn
      exact ae_of_all _ fun u => (hn z hb u).1
    · exact integrable_envelope C K
    · exact ae_of_all _ fun u => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_leftDifference_eq k z u] with n hn
        exact congrArg (fun a : ℝ => a / (4 * u ^ 2)) hn.symm
  · apply tendsto_integral_filter_of_dominated_convergence (envelope C K)
    · exact Eventually.of_forall fun n =>
        (measurable_left_quotient ((powerApprox_contDiff k n).continuous.measurable.comp
          measurable_swap) z.swap).aestronglyMeasurable
    · filter_upwards [hn] with n hn
      exact ae_of_all _ fun u => (hn z hb u).2
    · exact integrable_envelope C K
    · exact ae_of_all _ fun u => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_rightDifference_eq k z u] with n hn
        exact congrArg (fun a : ℝ => a / (4 * u ^ 2)) hn.symm

theorem tendsto_powerApprox_pairGenerator (k : ℕ) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) :
    Tendsto (fun n => pairGenerator (powerApprox k n) z) atTop
      (𝓝 (pairGenerator (killedPower k) z)) :=
  (tendsto_powerApprox_generators k hz).1.add (tendsto_powerApprox_generators k hz).2

theorem powerApprox_generator_uniform_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc δ R ×ˢ Icc δ R,
      |pairGenerator (powerApprox k n) z| ≤ B := by
  obtain ⟨C, K, _, _, hn⟩ := powerApprox_uniform_envelope k hδ R
  refine ⟨2 * ∫ u, envelope C K u, ?_⟩
  filter_upwards [hn] with n hn
  intro z hz
  have hM := (powerApprox_contDiff k n).continuous.measurable
  have hL : Integrable (fun u => leftDifference (powerApprox k n) z u / (4 * u ^ 2)) :=
    (integrable_envelope C K).mono' (measurable_left_quotient hM z).aestronglyMeasurable
      (ae_of_all _ fun u => (hn z hz u).1)
  have hR : Integrable (fun u => rightDifference (powerApprox k n) z u / (4 * u ^ 2)) :=
    (integrable_envelope C K).mono'
      (measurable_left_quotient (hM.comp measurable_swap) z.swap).aestronglyMeasurable
      (ae_of_all _ fun u => (hn z hz u).2)
  have hLB : |leftGenerator (powerApprox k n) z| ≤ ∫ u, envelope C K u :=
    abs_integral_le_integral_abs.trans (integral_mono_ae hL.abs (integrable_envelope C K)
      (ae_of_all _ fun u => (hn z hz u).1))
  have hRB : |rightGenerator (powerApprox k n) z| ≤ ∫ u, envelope C K u :=
    abs_integral_le_integral_abs.trans (integral_mono_ae hR.abs (integrable_envelope C K)
      (ae_of_all _ fun u => (hn z hz u).2))
  exact (abs_add_le _ _).trans (by linarith)

theorem continuous_powerApprox_generator (k n : ℕ) :
    Continuous (pairGenerator (powerApprox k n)) := by
  obtain ⟨C, K, hK, hC, hL, hR⟩ := compact_test_bounds
    (powerApprox_contDiff k n) (powerApprox_compact k n)
  exact (continuous_leftGenerator (powerApprox_contDiff k n).continuous hC hK hL).add
    (continuous_rightGenerator (powerApprox_contDiff k n).continuous hC hK hR)

#print axioms integrable_killed_quotients
#print axioms tendsto_powerApprox_pairGenerator
#print axioms powerApprox_generator_uniform_bound

end CriticalFK.F04.Localization
