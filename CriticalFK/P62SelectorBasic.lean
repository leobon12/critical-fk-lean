import CriticalFK.P62Basic
import QLE.XaTools

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 S31 MoT.S03A2

theorem nearParameter_mem (n : ℕ) : nearParameter n ∈ Ioo (0 : ℝ) 2 := by
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have hi : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hp := one_div_pos.mpr hn
  constructor <;> dsimp [nearParameter] <;> linarith

theorem nearParameter_tendsto : Tendsto nearParameter atTop (𝓝[<] (2 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall fun n => (nearParameter_mem n).2⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) + 2)
      tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp ht
  change Tendsto (fun n => nearParameter n) atTop (𝓝 2)
  simpa only [nearParameter, one_div, Function.comp_def, sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub hi

theorem normalized_local {γ : ℝ} (hγ : γ < 2) {U : Window} (h : Fld U) :
    LocalMeasure U (normalizedChaos γ h) := by
  have hp : 0 < 2 * (2 - γ) := by positivity
  have hc : ((ENNReal.ofReal (2 * (2 - γ)))⁻¹) < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hp)
  have hq := qArea_local γ h
  refine ⟨?_, fun K hK hKU => ?_⟩
  · simp [normalizedChaos, Measure.smul_apply, hq.1]
  · simpa only [normalizedChaos, Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hc (hq.2 K hK hKU)

theorem measurable_normalized (γ : ℝ) (U : Window) :
    Measurable (normalizedChaos γ (U := U)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [normalizedChaos, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hB).comp ((MoT.S03A2M.choice_borel γ).1 U).1).const_mul _

theorem chaos_vg_iff {U : Window} (a : ℕ → ℕ) (h : Fld U) (μ : Measure ℂ) :
    ChaosSequenceLimit a h μ ↔ Vg (points U)
      (fun n => normalizedChaos (nearParameter (a n)) h) μ := by
  constructor
  · rintro ⟨hl, ht⟩
    exact ⟨hl.1, hl.2, fun f hc hs hu => ht ⟨f, hc⟩ ⟨hs, hu⟩⟩
  · rintro ⟨h0, hfin, ht⟩
    exact ⟨⟨h0, hfin⟩, fun f hf => ht f f.continuous hf.1 hf.2⟩

theorem normalized_locFin {U : Window} (a : ℕ → ℕ) (h : Fld U) :
    LocFin (points U) (fun n => normalizedChaos (nearParameter (a n)) h) := by
  intro K hK hKU
  exact Eventually.of_forall fun n => (normalized_local (nearParameter_mem (a n)).2 h).2 K hK hKU

theorem chaos_localVague_iff {U : Window} (a : ℕ → ℕ) (h : Fld U) (μ : Measure ℂ) :
    ChaosSequenceLimit a h μ ↔ Lib.N76_1VagueLocal.LocalVague (points U)
      (fun n => normalizedChaos (nearParameter (a n)) h) μ :=
  (chaos_vg_iff a h μ).trans (MoT.S03A2M.vg_iff (normalized_locFin a h) μ)

theorem chaos_limit_unique {U : Window} {a : ℕ → ℕ} {h : Fld U} {μ ν : Measure ℂ}
    (hμ : ChaosSequenceLimit a h μ) (hν : ChaosSequenceLimit a h ν) : μ = ν :=
  ((chaos_vg_iff a h μ).1 hμ).unique U.isOpen ((chaos_vg_iff a h ν).1 hν)

theorem chaos_exists_measurable (U : Window) (a : ℕ → ℕ) :
    MeasurableSet {h : Fld U | ∃ μ, ChaosSequenceLimit a h μ} := by
  have he : {h : Fld U | ∃ μ, ChaosSequenceLimit a h μ} =
      {h : Fld U | ∃ μ, Lib.N76_1VagueLocal.LocalVague (points U)
        (fun n => normalizedChaos (nearParameter (a n)) h) μ} := by
    ext h
    exact exists_congr fun μ => chaos_localVague_iff a h μ
  rw [he]
  apply Lib.N76_1VagueCertificate.measurableSet_exists_localVague U.isOpen
    (fun n => measurable_normalized _ U)
  intro f hc hs hu n
  exact measurable_normalized_integral _ (f := ⟨f, hc⟩) ⟨hs, hu⟩

theorem criticalChaos_spec {U : Window} {h : Fld U}
    (H : ∃ μ, ChaosSequenceLimit chaosSubsequence h μ) :
    ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
  simpa only [criticalChaos, dite_eq_left H] using H.choose_spec

/-- The frozen choice is measurable on every field, including its zero default. -/
theorem measurable_criticalChaos (U : Window) : Measurable (criticalChaos (U := U)) := by
  have hm := Lib.N76_1VagueReader.measurable_measure_choice U.isOpen
    (fun n => measurable_normalized (nearParameter (chaosSubsequence n)) U)
    (fun f hc hs hu n => measurable_normalized_integral _ (f := ⟨f, hc⟩) ⟨hs, hu⟩)
  convert hm using 1
  funext h
  change criticalChaos h = if H : ∃ μ, Lib.N76_1VagueLocal.LocalVague (points U)
    (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h) μ then H.choose else 0
  by_cases H : ∃ μ, ChaosSequenceLimit chaosSubsequence h μ
  · have HV : ∃ μ, Lib.N76_1VagueLocal.LocalVague (points U)
        (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h) μ :=
      ⟨H.choose, (chaos_localVague_iff _ _ _).1 H.choose_spec⟩
    rw [dite_eq_left HV]
    exact chaos_limit_unique (criticalChaos_spec H)
      ((chaos_localVague_iff _ _ _).2 HV.choose_spec)
  · have HV : ¬ ∃ μ, Lib.N76_1VagueLocal.LocalVague (points U)
        (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h) μ := by
      rintro ⟨μ, hμ⟩
      exact H ⟨μ, (chaos_localVague_iff _ _ _).2 hμ⟩
    simp only [criticalChaos, dite_eq_right H, dite_eq_right HV]

end CriticalFK.P62
