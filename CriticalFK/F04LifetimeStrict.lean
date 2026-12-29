import CriticalFK.F04SequenceSupport
import CriticalFK.F04SequenceLifetime

/-! # Every finite local time lies strictly before the sequence lifetime. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

lemma eventually_mem_open_core {p : ℝ × ℝ} (hp : p ∈ positiveQuadrant) :
    ∀ᶠ k : ℕ in atTop, p ∈ Ioo (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) ×ˢ
      Ioo (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) := by
  let w : CadlagPath := ⟨fun _ => 0, IsCadlag.const⟩
  have hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ (0 : ℝ≥0),
      ε ≤ |(p + w.val t).1| ∧ ε ≤ |(p + w.val t).2| := by
    refine ⟨min p.1 p.2, lt_min hp.1 hp.2, fun t ht => ?_⟩
    simpa only [w, add_zero, abs_of_pos hp.1, abs_of_pos hp.2] using
      And.intro (min_le_left p.1 p.2) (min_le_right p.1 p.2)
  filter_upwards [eventually_positive_values_in_openBox hsep] with k hk
  simpa only [w, add_zero] using hk 0 le_rfl (by simpa only [w, add_zero] using hp)

theorem Compatible.localTime_lt_lifetime {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n)) (n : ℕ) :
    ((v n).1 : ℝ≥0∞) < sequenceLifetime v := by
  by_contra hn
  have hT : sequenceLifetime v ≤ ((v n).1 : ℝ≥0∞) := le_of_not_gt hn
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_mem_open_core (hs n).terminal)
  obtain ⟨J, hJ⟩ := exists_nat_ge (v n).1
  let m := max n (max K J)
  have hnm : n ≤ m := le_max_left _ _
  have hKm : K ≤ N + m := by dsimp [m]; omega
  have hJm : J ≤ N + m := by dsimp [m]; omega
  have he : (v m).1 = (v n).1 := by
    apply le_antisymm
    · have h := (le_iSup (fun k => ((v k).1 : ℝ≥0∞)) m).trans hT
      exact_mod_cast h
    · exact hv.times_mono hnm
  have ht : (v m).1 < ((N + m : ℕ) : ℝ≥0) + 1 := by
    rw [he]
    have hm : (J : ℝ≥0) ≤ ((N + m : ℕ) : ℝ≥0) := by exact_mod_cast hJm
    exact (hJ.trans hm).trans_lt (lt_add_one _)
  apply (hs m).exits ht
  have hp := hK (N + m) hKm
  rw [he, ← hv.values_eq hnm le_rfl]
  exact hp

lemma Compatible.lifetime_pos {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n)) :
    0 < sequenceLifetime v := bot_le.trans_lt (hv.localTime_lt_lifetime hs 0)

#print axioms Compatible.localTime_lt_lifetime

end CriticalFK.F04.Localization
