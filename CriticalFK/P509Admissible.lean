import CriticalFK.P509Laws
import CriticalFK.P509Grid
import CriticalFK.P395Lift

/-! P509: admissibility of the actual experiment and its lift (pp. 181-182). -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P509
open I01 F14 S08 S19

theorem MainRawAdmissible_of : CriticalFK.I01.MainRawAdmissible := by
  intro c buffers s interval hs hf
  obtain ⟨p₀, C, hC, hdom⟩ := MainRawDomination_of
  obtain ⟨hv, h1, h2, h3, h4⟩ := hs
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.eventually_ge_atTop p₀)
  have hshift : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  have hb : 1 ≤ c.exponents.b := by
    have := hv.1; unfold Exponents.Admissible at this; linarith [this.2.2.2.2.2.2.2.1,
      this.2.2.2.2.2.2.2.2.1]
  refine ⟨n₀, ⟨hv, h1.comp hshift, h2.comp hshift, h3.comp hshift, hshift.eventually h4⟩,
    fun n => ⟨MainProbability_of _, mainPath_measurable, fun t => mainBad_measurable _ _ _ _ t⟩,
    ⟨3, by norm_num, fun n => ⟨fun z => mainBad_candidates _ _ _ _ z,
      candidate_card c _ _ hb, ?_, ?_⟩⟩, fun n => hf (n + n₀), ⟨C, hC, fun n => ?_⟩⟩
  · intro t ht u hu
    obtain ⟨m, rfl, -, -, -, a1, a2⟩ := candidate_iff _ _ _ _ ht
    obtain ⟨k, rfl, -, -, -, b1, b2⟩ := candidate_iff _ _ _ _ hu
    have hT : 0 < timeWidth (s (n + n₀)).T (s (n + n₀)).N := mul_pos (T_pos _) (Real.exp_pos _)
    have he : 3 * (s (n + n₀)).T * Real.exp (-((s (n + n₀)).N : ℝ)) =
      3 * timeWidth (s (n + n₀)).T (s (n + n₀)).N := by unfold timeWidth; ring
    change _ ≤ 3 * (s (n + n₀)).T * Real.exp (-((s (n + n₀)).N : ℝ))
    rw [he, abs_le]
    push_cast
    constructor <;> linarith
  · intro t ht
    obtain ⟨m, rfl, -, a1, a2, -⟩ := candidate_iff _ _ _ _ ht
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  · have h := hdom (s (n + n₀)).p (hn₀ _ (Nat.le_add_left _ _))
    let g : (Fin (segmentBudget (s (n + n₀)).p) → RawMove) →
        (Fin (segmentBudget (s (n + n₀)).p) → Fin 2 → ℤ) := fun w i a =>
      if (if a = (0 : Fin 2) then (w i).1 = .left else (w i).1 = .right) then (w i).2 else 0
    have hg : Measurable g := measurable_of_countable _
    have h' := Measure.map_mono h hg
    rw [Measure.map_smul, Measure.map_map hg (measurable_of_countable _)] at h'
    refine le_trans (le_of_eq ?_) h'
    refine congrArg (fun F => Measure.map F (finiteBalancedLaw (s (n + n₀)).p)) ?_
    · funext z i a
      exact path_step z i a
    · exact hg.aemeasurable

theorem E10_1_actual_of : CriticalFK.I01.E10_1_actual := by
  intro c buffers s interval hs hf n
  have hv := hs.1
  have he := hv.1
  unfold Exponents.Admissible at he
  have hb : 1 < c.exponents.b := he.2.2.2.2.2.2.2.1.trans he.2.2.2.2.2.2.2.2.1
  have ht : 0 < c.exponents.tau := by linarith [he.1]
  have hB : 0 < c.failureExponent := hv.2.2.2.2.2.1
  have : IsProbabilityMeasure (finiteBalancedLaw (s n).p) := MainProbability_of _
  have hN : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  obtain ⟨h1, -, h3, -, h5⟩ := P395.E10_1_of (finiteBalancedLaw (s n).p)
    (S20.liftEvent c (mainExperiment c buffers s interval) n)
    (mainBad c buffers (s n) (interval n)) (mainCandidates c (s n) (interval n)) c.moment
    (c.failureExponent * (s n).N) (c.exponents.tau * (c.exponents.b - 1) * (s n).N)
    MeasurableSet.of_discrete (fun t => mainBad_measurable _ _ _ _ t)
    (fun z => mainBad_candidates _ _ _ _ z) (by positivity)
    (mul_nonneg (mul_nonneg ht.le (by linarith)) hN)
    (by rw [← neg_mul]; exact hf n) (fun z hz => hz)
  exact ⟨h1, h3, h5⟩

end CriticalFK.P509
