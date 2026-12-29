import CriticalFK.S01StatementsLocalLaws
import MoT.S09B2BA
import QuantumZipper.Proofs.LQG.VagueUniqueOn

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem criticalChaos_local {U : Window} (h : Fld U) :
    LocalMeasure U (criticalChaos h) := by
  unfold criticalChaos
  split_ifs with H
  · exact H.choose_spec.1
  · exact ⟨by simp, fun _ _ _ => by simp⟩

theorem sequenceLimit_unique {U : Window} {a : ℕ → ℕ} {h : Fld U}
    {μ ν : Measure ℂ} (H : ChaosSequenceLimit a h μ)
    (H' : ChaosSequenceLimit a h ν) : μ = ν := by
  apply QuantumZipper.isVagueLimitOn_unique U.isOpen
    (μs := fun n => normalizedChaos (nearParameter (a n)) h)
  · exact ⟨H.1.1, H.1.2, fun f hf hfc hfU => H.2 ⟨f, hf⟩ ⟨hfc, hfU⟩⟩
  · exact ⟨H'.1.1, H'.1.2, fun f hf hfc hfU => H'.2 ⟨f, hf⟩ ⟨hfc, hfU⟩⟩

theorem criticalChaos_eq {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ) : criticalChaos h = μ := by
  have he : ∃ ν, ChaosSequenceLimit chaosSubsequence h ν := ⟨μ, H⟩
  unfold criticalChaos
  rw [dite_eq_left he]
  exact sequenceLimit_unique he.choose_spec H

theorem chaosSubsequence_strictMono : StrictMono chaosSubsequence := by
  unfold chaosSubsequence
  split_ifs with H
  · exact H.choose_spec.1
  · exact strictMono_id

theorem nearParameter_tendsto : Tendsto nearParameter atTop (𝓝 2) := by
  change Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 2)) atTop (𝓝 2)
  have H : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => show (n : ℝ) ≤ n + 2 by linarith) tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub H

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

theorem sequenceLimit_shift {U : Window} {h : Fld U} {μ : Measure ℂ}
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
    exact criticalChaos_eq (sequenceLimit_shift Hh c)
  · have H' : ¬ ∃ μ, ChaosSequenceLimit chaosSubsequence (shift h c) μ := by
      rintro ⟨μ, hμ⟩
      have hb := sequenceLimit_shift hμ (-c)
      have he : shift (shift h c) (-c) = h := by
        ext φ
        simp only [MoT.S03F1.shift_eval]
        ring
      rw [he] at hb
      exact H ⟨_, hb⟩
    simp only [criticalChaos, dite_eq_right H, dite_eq_right H', smul_zero]

theorem criticalChaos_shift_null {U : Window} (h : Fld U) (c : ℝ) (N : Set ℂ) :
    criticalChaos (shift h c) N = 0 ↔ criticalChaos h N = 0 := by
  rw [criticalChaos_shift, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
  exact or_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

#print axioms criticalChaos_shift
end CriticalFK.P52
