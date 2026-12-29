import CriticalFK.F04LifetimeStrict
import BrownianMotion.Continuity.LimitModification

/-! # A measurable coordinate construction from compatible stopped paths. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization

def gluedCoordinates (z : ℝ × ℝ) (v : ℕ → StoppedPath) (t : ℝ≥0) : ℝ × ℝ :=
  limUnder atTop (fun n => if t < (v n).1 then z + (v n).2.val t else 0)

lemma measurable_gluedCoordinates (z : ℝ × ℝ) : Measurable (gluedCoordinates z) := by
  apply Measurable.of_eval
  intro t
  apply measurable_limUnder
  intro n
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply n).fst)
    _ measurable_const
  exact measurable_const.add ((measurable_pi_apply t).comp
    (measurable_subtype_coe.comp (measurable_pi_apply n).snd))

lemma gluedCoordinates_after {z : ℝ × ℝ} {v : ℕ → StoppedPath} {t : ℝ≥0}
    (ht : sequenceLifetime v ≤ (t : ℝ≥0∞)) : gluedCoordinates z v t = 0 := by
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr
  intro n
  have hn : (v n).1 ≤ t := by
    have h := (le_iSup (fun k => ((v k).1 : ℝ≥0∞)) n).trans ht
    exact_mod_cast h
  simp only [if_neg (not_lt_of_ge hn)]

lemma Compatible.gluedCoordinates_eq {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) {n : ℕ} {t : ℝ≥0} (ht : t < (v n).1) :
    gluedCoordinates z v t = z + (v n).2.val t := by
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hnk
  rw [if_pos (ht.trans_le (hv.times_mono hnk)), hv.values_eq hnk ht.le]

lemma exists_localTime_gt {v : ℕ → StoppedPath} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < sequenceLifetime v) : ∃ n, t < (v n).1 := by
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp ht
  exact ⟨n, by exact_mod_cast hn⟩

lemma Compatible.gluedCoordinates_positive {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n)) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < sequenceLifetime v) : gluedCoordinates z v t ∈ positiveQuadrant := by
  obtain ⟨n, hn⟩ := exists_localTime_gt ht
  rw [hv.gluedCoordinates_eq hn]
  exact (hs n).positive hn.le

lemma Compatible.gluedCoordinates_initial {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) (hs : ∀ n, LocalSupported z (N + n) (v n)) :
    gluedCoordinates z v 0 = z := by
  obtain ⟨n, hn⟩ := exists_localTime_gt (hv.lifetime_pos hs)
  rw [hv.gluedCoordinates_eq hn, (hs n).initial, add_zero]

lemma Compatible.gluedCoordinates_prefix {z : ℝ × ℝ} {N : ℕ} {v : ℕ → StoppedPath}
    (hv : Compatible z N v) {n : ℕ} {t : ℝ≥0} (ht : t < (v n).1) :
    stoppedPrefix t (gluedCoordinates z v) = stoppedPrefix t (translatedPath z (v n).2) := by
  funext s
  exact hv.gluedCoordinates_eq ((min_le_right s t).trans_lt ht)

#print axioms measurable_gluedCoordinates
#print axioms Compatible.gluedCoordinates_prefix

end CriticalFK.F04.Localization
