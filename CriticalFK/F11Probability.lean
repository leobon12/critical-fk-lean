import CriticalFK.F11Definitions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CriticalFK.F11

open Filter MeasureTheory
open scoped Topology ENNReal

theorem shell_events_subsequence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : ℕ → Set Ω)
    (h : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ E (r n) := by
  have hp (n : ℕ) : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n := by
    exact bot_lt_iff_ne_bot.mpr (pow_ne_zero n (by norm_num))
  obtain ⟨r, hr, he⟩ := extraction_forall_of_eventually
    (fun n => (h.eventually (gt_mem_nhds (hp n))).mono (fun _ h => h.le))
  refine ⟨r, hr, ?_⟩
  have hs : (∑' n, μ (E (r n))ᶜ) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∑' n, μ (E (r n))ᶜ) ≤ ∑' n, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum he
      _ = 2 := ENNReal.tsum_geometric_two
      _ < ∞ := by simp
  simpa only [Set.mem_compl_iff, not_not] using ae_eventually_notMem hs

theorem shell_covers_subsequence {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set X) (shells : ℕ → Finset ℕ)
    (hole : ℕ → ℕ → Set X) (good : ℕ → ℕ → Set Ω)
    (h : Tendsto (fun n => μ (shellCoverEvent K shells hole good n)ᶜ)
      atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ x ∈ K, ∃ s ∈ shells (r n), x ∈ hole (r n) s ∧ ω ∈ good (r n) s :=
  shell_events_subsequence μ (shellCoverEvent K shells hole good) h

theorem quantile_growth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (A unit : ℕ → ℝ) {p : ℝ≥0∞}
    (hp : 0 < p) (hu : ∀ n, 0 < unit n)
    (hq : ∀ᶠ n in atTop, p ≤ μ {ω | X n ω ≤ 2 * A n})
    (escape : ∀ M : ℝ,
      Tendsto (fun n => μ {ω | X n ω ≤ M * unit n}) atTop (𝓝 0)) :
    Tendsto (fun n => A n / unit n) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [(escape (2 * M)).eventually (gt_mem_nhds hp), hq] with n hn hqn
  by_contra hM
  have ha : A n ≤ M * unit n := (div_le_iff₀ (hu n)).mp (le_of_not_ge hM)
  have hi : {ω | X n ω ≤ 2 * A n} ⊆ {ω | X n ω ≤ (2 * M) * unit n} := by
    intro ω hω
    change X n ω ≤ 2 * A n at hω
    change X n ω ≤ (2 * M) * unit n
    exact hω.trans (by linarith)
  exact (not_lt_of_ge (hqn.trans (measure_mono hi))) hn

theorem quantile_growth_ennreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ≥0∞) (A unit : ℕ → ℝ) {p : ℝ≥0∞}
    (hp : 0 < p) (hu : ∀ n, 0 < unit n)
    (hq : ∀ᶠ n in atTop, p ≤ μ {ω | X n ω ≤ ENNReal.ofReal (2 * A n)})
    (escape : ∀ M : ℝ,
      Tendsto (fun n => μ {ω | X n ω ≤ ENNReal.ofReal (M * unit n)}) atTop (𝓝 0)) :
    Tendsto (fun n => A n / unit n) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [(escape (2 * M)).eventually (gt_mem_nhds hp), hq] with n hn hqn
  by_contra hM
  have ha : A n ≤ M * unit n := (div_le_iff₀ (hu n)).mp (le_of_not_ge hM)
  have hi : {ω | X n ω ≤ ENNReal.ofReal (2 * A n)} ⊆
      {ω | X n ω ≤ ENNReal.ofReal ((2 * M) * unit n)} := by
    intro ω hω
    change X n ω ≤ ENNReal.ofReal (2 * A n) at hω
    change X n ω ≤ ENNReal.ofReal ((2 * M) * unit n)
    exact hω.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact (not_lt_of_ge (hqn.trans (measure_mono hi))) hn

#print axioms shell_events_subsequence
#print axioms shell_covers_subsequence
#print axioms quantile_growth
#print axioms quantile_growth_ennreal

end CriticalFK.F11
