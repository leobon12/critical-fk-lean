import CriticalFK.P53Selector
import CriticalFK.P52Selector
import MoT.S03A2F

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51
open S01 MoT.S03A2

theorem normalizedChaos_restrict {U V : Window} (hVU : V ≤ U)
    {γ : ℝ} {h : Fld U}
    (H : Vg (points U) (MoT.areaSeq γ h) (MoT.qArea γ h)) :
    normalizedChaos γ (restrictField V h) =
      (normalizedChaos γ h).restrict (points V) := by
  have he : MoT.qArea γ (restrictField V h) = (MoT.qArea γ h).restrict (points V) :=
    qArea_unique ((H.restrict V.isOpen hVU).congr
      (Rep.window hVU (areaS_fits γ V) hVU (area_rep γ h) (area_rep γ _)))
  simp only [normalizedChaos, he, Measure.restrict_smul]

/-- Restriction of an existing selected limit needs no new existence theorem. -/
theorem sequenceLimit_restrict {U V : Window} (hVU : V ≤ U)
    {h : Fld U} {μ : Measure ℂ} (H : ChaosSequenceLimit chaosSubsequence h μ)
    (hg : ∀ᶠ n in atTop, Vg (points U) (MoT.areaSeq (nearParameter (chaosSubsequence n)) h)
      (MoT.qArea (nearParameter (chaosSubsequence n)) h)) :
    ChaosSequenceLimit chaosSubsequence (restrictField V h) (μ.restrict (points V)) := by
  apply (P53.chaosSequenceLimit_iff _ _ _).2
  have hv := ((P53.chaosSequenceLimit_iff _ _ _).1 H).restrict V.isOpen hVU
  apply hv.congr
  intro K hK hKV
  change K ⊆ points V at hKV
  filter_upwards [hg] with n hn
  rw [normalizedChaos_restrict hVU hn, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr hKV]

theorem eventually_qArea_limit_of_nonzero {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ) (hμ : μ ≠ 0) :
    ∀ᶠ n in atTop, Vg (points U) (MoT.areaSeq (nearParameter (chaosSubsequence n)) h)
      (MoT.qArea (nearParameter (chaosSubsequence n)) h) := by
  have hnz : ∀ᶠ n in atTop, MoT.qArea (nearParameter (chaosSubsequence n)) h ≠ 0 := by
    by_contra hn
    have hf : ∃ᶠ n in atTop, MoT.qArea (nearParameter (chaosSubsequence n)) h = 0 := by
      simpa only [Filter.not_eventually, not_not] using hn
    have H0 : ChaosSequenceLimit chaosSubsequence h 0 := by
      refine ⟨⟨by simp, fun _ _ _ => by simp⟩, fun φ hφ => ?_⟩
      have he : (∫ z, φ z ∂μ) = 0 :=
        tendsto_nhds_unique_of_frequently_eq (H.2 φ hφ) tendsto_const_nhds
          (hf.mono fun n hn => by simp [normalizedChaos, hn])
      simpa only [integral_zero_measure, he] using H.2 φ hφ
    exact hμ (P53.chaosSequenceLimit_unique H H0)
  filter_upwards [hnz] with n hn
  by_cases he : ∃ ν, QuantumZipper.IsVagueLimitOn (points U)
      (MoT.areaSeq (nearParameter (chaosSubsequence n)) h) ν
  · exact MoT.qArea_eq he.choose_spec
  · exact (hn (by simp [MoT.qArea, he])).elim

/-- The zero fallback can only remove mass, so one-sided locality holds without
assuming existence of critical chaos under a probability law. -/
theorem criticalChaos_restrict_ac {U V : Window} (hVU : V ≤ U) (h : Fld U) :
    (criticalChaos h).restrict (points V) ≪ criticalChaos (restrictField V h) := by
  by_cases hz : criticalChaos h = 0
  · simp [hz]
  · have H := P53.criticalChaos_limit_of_ne_zero hz
    rw [P53.criticalChaos_eq
      (sequenceLimit_restrict hVU H (eventually_qArea_limit_of_nonzero H hz))]

theorem criticalChaos_pin_equivalent {U : Window} (ρ : Test U) (h : Fld U) :
    criticalChaos (pin ρ h) ≪ criticalChaos h ∧
      criticalChaos h ≪ criticalChaos (pin ρ h) := by
  rw [pin, P52.criticalChaos_shift]
  exact ⟨Measure.smul_absolutelyContinuous,
    Measure.absolutelyContinuous_smul (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))⟩

#print axioms criticalChaos_restrict_ac
#print axioms criticalChaos_pin_equivalent

end CriticalFK.P51
