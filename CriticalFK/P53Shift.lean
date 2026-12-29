import CriticalFK.P53Weights
import MoT.S09B2BA

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01

theorem qArea_shift {U : Window} (γ : ℝ) (h : Fld U) (c : ℝ) :
    MoT.qArea γ (shift h c) =
      ENNReal.ofReal (Real.exp (γ * c)) • MoT.qArea γ h := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (MoT.areaSeq γ h) μ
  · obtain ⟨μ, hμ⟩ := H
    exact (MoT.S09B2B.area_shift_any (MoT.qArea_eq hμ) c).2
  · have H' : ¬ ∃ μ, QuantumZipper.IsVagueLimitOn (points U)
        (MoT.areaSeq γ (shift h c)) μ := by
      rintro ⟨μ, hμ⟩
      have hb := (MoT.S09B2B.area_shift_any (MoT.qArea_eq hμ) (-c)).1
      have he : shift (shift h c) (-c) = h := by
        ext φ
        simp only [MoT.S03F1.shift_eval]
        ring
      rw [he] at hb
      exact H ⟨_, hb⟩
    simp only [MoT.qArea, dite_eq_right H, dite_eq_right H', smul_zero]

theorem normalizedChaos_shift {U : Window} (γ : ℝ) (h : Fld U) (c : ℝ) :
    normalizedChaos γ (shift h c) =
      ENNReal.ofReal (Real.exp (γ * c)) • normalizedChaos γ h := by
  rw [normalizedChaos, qArea_shift, smul_comm]
  rfl

theorem chaosSequenceLimit_shift {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ) (c : ℝ) :
    ChaosSequenceLimit chaosSubsequence (shift h c)
      (ENNReal.ofReal (Real.exp (2 * c)) • μ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Measure.smul_apply, H.1.1]
  · intro K hK hKU
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.1.2 K hK hKU)
  · intro φ hφ
    have hc : Tendsto (fun n => Real.exp (nearParameter (chaosSubsequence n) * c))
        atTop (𝓝 (Real.exp (2 * c))) :=
      ((nearParameter_tendsto.comp chaosSubsequence_strictMono.tendsto_atTop).mul_const c).rexp
    simpa only [normalizedChaos_shift, integral_smul_measure, ENNReal.toReal_ofReal
      (Real.exp_nonneg _), smul_eq_mul] using hc.mul (H.2 φ hφ)

/-- Constant shifts preserve the selected limit, including its zero fallback. -/
theorem criticalChaos_shift {U : Window} (h : Fld U) (c : ℝ) :
    criticalChaos (shift h c) =
      ENNReal.ofReal (Real.exp (2 * c)) • criticalChaos h := by
  by_cases H : ∃ μ, ChaosSequenceLimit chaosSubsequence h μ
  · have Hh : ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
      simpa only [criticalChaos, dite_eq_left H] using H.choose_spec
    exact criticalChaos_eq (chaosSequenceLimit_shift Hh c)
  · have H' : ¬ ∃ μ, ChaosSequenceLimit chaosSubsequence (shift h c) μ := by
      rintro ⟨μ, hμ⟩
      have hb := chaosSequenceLimit_shift hμ (-c)
      have he : shift (shift h c) (-c) = h := by
        ext φ
        simp only [MoT.S03F1.shift_eval]
        ring
      rw [he] at hb
      exact H ⟨_, hb⟩
    simp only [criticalChaos, dite_eq_right H, dite_eq_right H', smul_zero]


end CriticalFK.P53
