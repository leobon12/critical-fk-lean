import CriticalFK.F04SequenceExcursions
import CriticalFK.F04SequenceLifetime

/-! # The perimeter vanishes throughout the tail before the finite lifetime. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem sequence_no_late_excursion {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, Compatible z N v) (M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ v ∂Q, sequenceLifetime v ≤ (M : ℝ≥0∞) →
      ∃ n, ∀ m, ¬ Excursion z ε (v n).1 (v (max n m)).1 (v (max n m)).2 := by
  let B := {v : ℕ → StoppedPath | sequenceLifetime v ≤ (M : ℝ≥0∞) ∧
    ∀ n, ∃ m, Excursion z ε (v n).1 (v (max n m)).1 (v (max n m)).2}
  have hb (n : ℕ) : Q B ≤ ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) *
      P (positiveExitEvent z (N + n) M) := by
    apply (measure_mono _).trans (sequence_tail_probability_le hP hz hmarg hc n M hε)
    intro v hv
    obtain ⟨m, hm⟩ := hv.2 n
    apply mem_iUnion.mpr
    refine ⟨m, ?_, hm⟩
    have h := (le_iSup (fun k => ((v k).1 : ℝ≥0∞)) n).trans hv.1
    exact_mod_cast h
  have hpos : z ∈ positiveQuadrant :=
    ⟨lt_of_lt_of_le (by positivity) hz.1.1, lt_of_lt_of_le (by positivity) hz.2.1⟩
  have hshift : Tendsto (fun n : ℕ => N + n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have hp := (raw_positiveExit_probability_tendsto hP hpos M).comp hshift
  have hlim : Tendsto (fun n => ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) *
      P (positiveExitEvent z (N + n) M)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto 0).comp hp
  have hzero : Q B = 0 := le_zero_iff.mp (ge_of_tendsto' hlim hb)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with v hv hM
  by_contra hn
  apply hv
  exact ⟨hM, by push_neg at hn; exact hn⟩

def VanishingTail (z : ℝ × ℝ) (v : ℕ → StoppedPath) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ m t, (v n).1 ≤ t → t < (v m).1 →
    pathPerimeter z t (v m).2 ≤ ε

theorem sequence_vanishingTail {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, Compatible z N v) : ∀ᵐ v ∂Q, VanishingTail z v := by
  have hn : ∀ k j : ℕ, ∀ᵐ v ∂Q, sequenceLifetime v ≤ (k : ℝ≥0∞) →
      ∃ n, ∀ m, ¬ Excursion z (1 / ((j : ℝ) + 1)) (v n).1
        (v (max n m)).1 (v (max n m)).2 := fun k j =>
    sequence_no_late_excursion hP hz hmarg hc k (by positivity)
  filter_upwards [hc, sequenceLifetime_finite hP hz hmarg hc,
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (hn k))] with v hv hfin hall
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (sequenceLifetime v).toNNReal
  have hM : sequenceLifetime v ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hfin.ne]
    exact_mod_cast hk
  obtain ⟨j, hj⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (eventually_lt_nhds hε)).exists
  obtain ⟨n, hn⟩ := hall k j hM
  refine ⟨n, fun m t hnt htm => ?_⟩
  have hnm : n ≤ m := by
    by_contra h
    exact (not_lt_of_ge ((hv.times_mono (le_of_not_ge h)).trans hnt)) htm
  have hbad := hn m
  rw [max_eq_right hnm] at hbad
  have hs : pathPerimeter z t (v m).2 ≤ 1 / ((j : ℝ) + 1) := by
    by_contra h
    exact hbad ⟨t, hnt, htm, lt_of_not_ge h⟩
  exact hs.trans hj.le

#print axioms sequence_vanishingTail

end CriticalFK.F04.Localization
