import CriticalFK.F04LocalLifetimeBound
import CriticalFK.F04ProjectiveLocalLaw

/-! # Finite lifetime of the compatible sequence of local laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def sequenceLifetime (v : ℕ → StoppedPath) : ℝ≥0∞ := ⨆ n, ((v n).1 : ℝ≥0∞)

lemma measurable_sequenceLifetime : Measurable sequenceLifetime := by
  apply Measurable.iSup
  intro n
  fun_prop

theorem levelLaw_lifetime_bound {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {n : ℕ} (hz : z ∈ coreBox n) :
    (∫⁻ v, (v.1 : ℝ≥0∞) ∂levelLaw P z n) ≤ ENNReal.ofReal ((z.1 + z.2) / 2) := by
  rw [levelLaw, stoppedLocalLaw, lintegral_map (by fun_prop)
    (measurable_stoppedSample (measurable_boxExit (Markov.raw_increment_filtration hP) z _ _ _))]
  exact localLaw_lintegral_time_le hP (by positivity) hz _

theorem sequenceLifetime_bound {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, ∀ n, levelRestriction z (N + n) (v (n + 1)) = v n) :
    (∫⁻ v, sequenceLifetime v ∂Q) ≤ ENNReal.ofReal ((z.1 + z.2) / 2) := by
  have hmono (n : ℕ) : ∀ᵐ v ∂Q, ((v n).1 : ℝ≥0∞) ≤ ((v (n + 1)).1 : ℝ≥0∞) := by
    filter_upwards [hc] with v hv
    have h := congrArg Prod.fst (hv n)
    change min (v (n + 1)).1 _ = (v n).1 at h
    rw [← h]
    exact_mod_cast min_le_left (v (n + 1)).1 _
  change (∫⁻ v, ⨆ n, ((v n).1 : ℝ≥0∞) ∂Q) ≤ _
  rw [lintegral_iSup_ae (fun n => by fun_prop) hmono]
  apply iSup_le
  intro n
  have h := levelLaw_lifetime_bound hP (coreBox_mono (Nat.le_add_right N n) hz)
  rw [← hmarg n, lintegral_map (by fun_prop) (measurable_pi_apply n)] at h
  exact h

theorem sequenceLifetime_finite {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {N : ℕ} (hz : z ∈ coreBox N) {Q : Measure (ℕ → StoppedPath)}
    (hmarg : ∀ n, Q.map (fun v => v n) = levelLaw P z (N + n))
    (hc : ∀ᵐ v ∂Q, ∀ n, levelRestriction z (N + n) (v (n + 1)) = v n) :
    ∀ᵐ v ∂Q, sequenceLifetime v < ⊤ :=
  ae_lt_top measurable_sequenceLifetime
    ((sequenceLifetime_bound hP hz hmarg hc).trans_lt ENNReal.ofReal_lt_top).ne

#print axioms sequenceLifetime_bound
#print axioms sequenceLifetime_finite

end CriticalFK.F04.Localization
