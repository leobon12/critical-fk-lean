import CriticalFK.P214Sweep
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Tonelli and first Borel--Cantelli for the actual active sets.
The pointwise survival input is explicit; none of these lemmas asserts a
fresh-field law or independence of different points. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

theorem jordanWindow_nonempty {U : Window} (hU : IsJordanWindow U) :
    (points U).Nonempty := by
  obtain ⟨f, hf, _⟩ := hU.1
  exact (Set.image_nonempty).mp hf.1.2.1.2.1

/-- The zero-pair point identity already normalizes the measure. -/
theorem probability_of_pair_survival {U : Window} {c : ℝ} {μ : Measure (Fld U)}
    (hU : (points U).Nonempty)
    (hp : ∀ z ∈ points U, ∀ k : ℕ,
      μ {h | z ∈ activeAreaSet U c h (2 * k)} = (1 / 2 : ℝ≥0∞) ^ k) :
    IsProbabilityMeasure μ := by
  obtain ⟨z, hz⟩ := hU
  constructor
  simpa only [mul_zero, activeAreaSet_zero, hz, ofPred_true, pow_zero] using hp z hz 0

/-- Tonelli for a measurable active-set graph and a spatially constant
survival probability. The spatial measure is ordinary plane volume. -/
theorem expected_active_area {U : Window} {c : ℝ} {μ : Measure (Fld U)} [SFinite μ]
    {n : ℕ} {p : ℝ≥0∞}
    (hm : MeasurableSet {x : Fld U × ℂ | x.2 ∈ activeAreaSet U c x.1 n})
    (hp : ∀ z ∈ points U, μ {h | z ∈ activeAreaSet U c h n} = p) :
    (∫⁻ h, volume (activeAreaSet U c h n) ∂μ) = p * volume (points U) := by
  have hTonelli : (∫⁻ h, volume (activeAreaSet U c h n) ∂μ) =
      ∫⁻ z, μ {h | z ∈ activeAreaSet U c h n} :=
    (Measure.prod_apply (μ := μ) (ν := volume) hm).symm.trans
      (Measure.prod_apply_symm hm)
  rw [hTonelli]
  have heq : (fun z => μ {h | z ∈ activeAreaSet U c h n}) =
      (points U).indicator (fun _ => p) := by
    funext z
    by_cases hz : z ∈ points U
    · simp only [indicator_of_mem hz, hp z hz]
    · rw [indicator_of_notMem hz]
      have he : {h | z ∈ activeAreaSet U c h n} = ∅ := by
        ext h
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hh => hz (activeAreaSet_subset U c h n hh)
      rw [he, measure_empty]
  have hmU : MeasurableSet (points U) := U.isOpen.measurableSet
  rw [heq, lintegral_indicator hmU, lintegral_const,
    Measure.restrict_apply_univ]

/-- The odd-depth estimate is purely monotonicity; no independence is used. -/
theorem expected_active_area_bound {U : Window} {c : ℝ} {μ : Measure (Fld U)}
    (hp : ∀ k : ℕ, (∫⁻ h, volume (activeAreaSet U c h (2 * k)) ∂μ) =
      (1 / 2 : ℝ≥0∞) ^ k * volume (points U)) (n : ℕ) :
    (∫⁻ h, volume (activeAreaSet U c h n) ∂μ) ≤
      (1 / 2 : ℝ≥0∞) ^ (n / 2) * volume (points U) := by
  rw [← hp (n / 2)]
  apply lintegral_mono
  intro h
  apply measure_mono
  apply activeAreaSet_antitone
  omega

/-- Every fixed point eventually leaves all active sets. The assertion is
about that fixed point and does not quantify over all plane points a.e. -/
theorem ae_point_terminates {U : Window} {c : ℝ} {μ : Measure (Fld U)} {z : ℂ}
    (hp : ∀ k : ℕ, μ {h | z ∈ activeAreaSet U c h (2 * k)} =
      (1 / 2 : ℝ≥0∞) ^ k) :
    ∀ᵐ h ∂μ, ∃ N : ℕ, ∀ n ≥ N, z ∉ activeAreaSet U c h n := by
  have hs : (∑' k : ℕ, μ {h | z ∈ activeAreaSet U c h (2 * k)}) ≠ ∞ := by
    simp only [hp, one_div, ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hs] with h hh
  obtain ⟨K, hK⟩ := eventually_atTop.mp hh
  refine ⟨2 * K, fun n hn hz => hK K le_rfl ?_⟩
  exact activeAreaSet_antitone U c h hn hz

/-- The countable experiment in the last clause of U6.2f. -/
theorem ae_countable_points_terminate {U : Window} {c : ℝ} {μ : Measure (Fld U)}
    (hp : ∀ z ∈ points U, ∀ k : ℕ,
      μ {h | z ∈ activeAreaSet U c h (2 * k)} = (1 / 2 : ℝ≥0∞) ^ k)
    (z : ℕ → ℂ) (hz : ∀ i, z i ∈ points U) :
    ∀ᵐ h ∂μ, ∀ i, ∃ N : ℕ, ∀ n ≥ N, z i ∉ activeAreaSet U c h n := by
  exact ae_all_iff.mpr fun i => ae_point_terminates (hp (z i) (hz i))

end CriticalFK.P214
