import CriticalFK.P47Kernel
import MoT.S03A2M
import Mathlib.Probability.Kernel.MeasurableIntegral

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P47
open S01
open MoT.S03A2 Lib.N76_1VagueLocal

theorem measurable_normalizedChaos (γ : ℝ) (U : Window) :
    Measurable (normalizedChaos γ : Fld U → Measure ℂ) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  exact measurable_const.mul ((Measure.measurable_coe hB).comp
    ((MoT.S03A2M.choice_borel γ).1 U).1)

theorem measurable_integral_normalizedChaos (γ : ℝ) (U : Window)
    {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (fun h : Fld U => ∫ z, f z ∂normalizedChaos γ h) := by
  let κ : Kernel (Fld U) ℂ := ⟨normalizedChaos γ, measurable_normalizedChaos γ U⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem nearParameter_mem (n : ℕ) : nearParameter n ∈ Ioo (0 : ℝ) 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hi : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
  have hi' : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  constructor <;> dsimp [nearParameter] <;> linarith

theorem normalizedChaos_local {γ : ℝ} (hγ : γ < 2) {U : Window} (h : Fld U) :
    LocalMeasure U (normalizedChaos γ h) := by
  have hc : (ENNReal.ofReal (2 * (2 - γ)))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))
  have hq : LocalMeasure U (MoT.qArea γ h) := by
    unfold MoT.qArea
    split_ifs with H
    · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
    · exact ⟨by simp, fun _ _ _ => by simp⟩
  refine ⟨?_, fun K hK hKU => ENNReal.mul_lt_top hc (hq.2 K hK hKU)⟩
  simp [normalizedChaos, Measure.smul_apply, hq.1]

theorem chaosSequenceLimit_iff_vague {U : Window} (a : ℕ → ℕ) (h : Fld U)
    (μ : Measure ℂ) : ChaosSequenceLimit a h μ ↔
      Vg (points U) (fun n => normalizedChaos (nearParameter (a n)) h) μ := by
  constructor
  · rintro ⟨hl, ht⟩
    exact ⟨hl.1, hl.2, fun f hf hfc hfU => ht ⟨f, hf⟩ ⟨hfc, hfU⟩⟩
  · rintro ⟨h0, hf, ht⟩
    exact ⟨⟨h0, hf⟩, fun φ hφ => ht φ φ.continuous hφ.1 hφ.2⟩

theorem chaosSequenceLimit_iff_localVague {U : Window} (a : ℕ → ℕ) (h : Fld U)
    (μ : Measure ℂ) : ChaosSequenceLimit a h μ ↔
      LocalVague (points U) (fun n => normalizedChaos (nearParameter (a n)) h) μ := by
  rw [chaosSequenceLimit_iff_vague]
  exact MoT.S03A2M.vg_iff
    (fun K hK hKU => Eventually.of_forall fun n =>
      (normalizedChaos_local (nearParameter_mem (a n)).2 h).2 K hK hKU) μ

theorem criticalChaos_eq {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ) : criticalChaos h = μ := by
  have he : ∃ ν, ChaosSequenceLimit chaosSubsequence h ν := ⟨μ, H⟩
  unfold criticalChaos
  rw [dite_eq_left he]
  exact ((chaosSequenceLimit_iff_vague _ _ _).1 he.choose_spec).unique U.isOpen
    ((chaosSequenceLimit_iff_vague _ _ _).1 H)

/-- The fixed subsequence selector is measurable on every open window,
including at fields where its specified default is zero. -/
theorem measurable_criticalChaos (U : Window) :
    Measurable (criticalChaos (U := U)) := by
  have hm := fun n => measurable_normalizedChaos (nearParameter (chaosSubsequence n)) U
  have hI := fun (f : ℂ → ℝ) (hf : Continuous f) (_ : HasCompactSupport f)
      (_ : tsupport f ⊆ points U) n =>
    measurable_integral_normalizedChaos (nearParameter (chaosSubsequence n)) U hf.measurable
  convert Lib.N76_1VagueReader.measurable_measure_choice U.isOpen hm hI using 1
  funext h
  change criticalChaos h = if H : ∃ μ, LocalVague (points U)
    (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h) μ then H.choose else 0
  by_cases H : ∃ μ, LocalVague (points U)
      (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h) μ
  · rw [dite_eq_left H]
    exact criticalChaos_eq ((chaosSequenceLimit_iff_localVague _ _ _).2 H.choose_spec)
  · rw [dite_eq_right H]
    apply dite_eq_right
    rintro ⟨μ, hμ⟩
    exact H ⟨μ, (chaosSequenceLimit_iff_localVague _ _ _).1 hμ⟩

end CriticalFK.P47
