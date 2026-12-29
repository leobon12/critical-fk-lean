import CriticalFK.S01StatementsTransfer
import MoT.S03A2MA

/-! The total critical selector is Borel and its successful values are unique. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03A2 Lib.N76_1VagueLocal

theorem nearParameter_mem (n : ℕ) : nearParameter n ∈ Ioo (0 : ℝ) 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 < (n : ℝ) + 2 := by positivity
  constructor
  · dsimp [nearParameter]
    have : 1 / ((n : ℝ) + 2) < 2 := (div_lt_iff₀ hp).2 (by linarith)
    linarith
  · dsimp [nearParameter]
    linarith [one_div_pos.mpr hp]

theorem qArea_localMeasure (γ : ℝ) {U : Window} (h : Fld U) :
    LocalMeasure U (MoT.qArea γ h) := by
  unfold MoT.qArea
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨by simp, by simp⟩

theorem normalizedChaos_localMeasure {γ : ℝ} (hγ : γ < 2)
    {U : Window} (h : Fld U) : LocalMeasure U (normalizedChaos γ h) := by
  have H := qArea_localMeasure γ h
  have hc : (ENNReal.ofReal (2 * (2 - γ)))⁻¹ < ⊤ := by
    simp only [ENNReal.inv_lt_top, ENNReal.ofReal_pos]
    positivity
  refine ⟨?_, fun K hK hKU => ?_⟩
  · simp [normalizedChaos, Measure.smul_apply, H.1]
  · simpa only [normalizedChaos, Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hc (H.2 K hK hKU)

theorem measurable_normalizedChaos (γ : ℝ) (U : Window) :
    Measurable (normalizedChaos γ (U := U)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [normalizedChaos, Measure.smul_apply, smul_eq_mul]
  exact measurable_const.mul ((Measure.measurable_coe hB).comp (MoT.S03A2M.area_borel γ U).1)

theorem measurable_integral_of_localMeasure {A : Type} [MeasurableSpace A]
    {U : Window} {M : A → Measure ℂ} (hm : Measurable M)
    (hM : ∀ a, LocalMeasure U (M a)) (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    Measurable (fun a => ∫ z, φ z ∂M a) := by
  have hi : ∀ a, Integrable φ (M a) := fun a =>
    integrable_of_testFun φ.continuous hφ.1 ((hM a).2 _ hφ.1 hφ.2)
  simp only [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi _)]
  exact (((Measure.measurable_lintegral φ.continuous.measurable.ennreal_ofReal).comp hm).ennreal_toReal).sub
    (((Measure.measurable_lintegral φ.continuous.measurable.neg.ennreal_ofReal).comp hm).ennreal_toReal)

theorem chaosSequenceLimit_iff {U : Window} (a : ℕ → ℕ) (h : Fld U) (μ : Measure ℂ) :
    ChaosSequenceLimit a h μ ↔
      Vg (points U) (fun n => normalizedChaos (nearParameter (a n)) h) μ := by
  constructor
  · rintro ⟨hμ, H⟩
    exact ⟨hμ.1, hμ.2, fun f hf hc hs => H ⟨f, hf⟩ ⟨hc, hs⟩⟩
  · rintro ⟨hμ, hfin, H⟩
    exact ⟨⟨hμ, hfin⟩, fun f hf => H f f.continuous hf.1 hf.2⟩

theorem chaosSequenceLimit_unique {U : Window} {a : ℕ → ℕ} {h : Fld U}
    {μ ν : Measure ℂ} (hμ : ChaosSequenceLimit a h μ) (hν : ChaosSequenceLimit a h ν) :
    μ = ν :=
  Vg.unique U.isOpen ((chaosSequenceLimit_iff a h μ).1 hμ)
    ((chaosSequenceLimit_iff a h ν).1 hν)

theorem criticalChaos_eq {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ) : criticalChaos h = μ := by
  have he : ∃ ν, ChaosSequenceLimit chaosSubsequence h ν := ⟨μ, H⟩
  rw [criticalChaos, dite_eq_left he]
  exact chaosSequenceLimit_unique he.choose_spec H

theorem criticalChaos_localMeasure {U : Window} (h : Fld U) :
    LocalMeasure U (criticalChaos h) := by
  unfold criticalChaos
  split_ifs with H
  · exact H.choose_spec.1
  · exact ⟨by simp, by simp⟩

theorem criticalChaos_limit_of_ne_zero {U : Window} {h : Fld U}
    (H : criticalChaos h ≠ 0) : ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
  unfold criticalChaos at *
  split_ifs at * with he
  · exact he.choose_spec
  · exact False.elim (H rfl)

theorem measurable_criticalChaos (U : Window) : Measurable (criticalChaos (U := U)) := by
  let m : ℕ → Fld U → Measure ℂ := fun n h => normalizedChaos (nearParameter (chaosSubsequence n)) h
  have hm : ∀ n, Measurable (m n) := fun n => measurable_normalizedChaos _ U
  have hfin : ∀ h, LocFin (points U) (fun n => m n h) := fun h K hK hKU =>
    Eventually.of_forall fun n => (normalizedChaos_localMeasure (nearParameter_mem _).2 h).2 K hK hKU
  have he : ∀ h μ, ChaosSequenceLimit chaosSubsequence h μ ↔
      LocalVague (points U) (fun n => m n h) μ := fun h μ =>
    (chaosSequenceLimit_iff _ _ _).trans (MoT.S03A2M.vg_iff (hfin h) μ)
  have hI : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ points U →
      ∀ n, Measurable fun h => ∫ z, f z ∂m n h := fun f hf hc hs n =>
    measurable_integral_of_localMeasure (hm n)
      (fun h => normalizedChaos_localMeasure (nearParameter_mem _).2 h) ⟨f, hf⟩ ⟨hc, hs⟩
  convert Lib.N76_1VagueReader.measurable_measure_choice U.isOpen hm hI using 1
  funext h
  split_ifs with H
  · exact criticalChaos_eq ((he _ _).2 H.choose_spec)
  · exact dite_eq_right (fun ⟨μ, hμ⟩ => H ⟨μ, (he _ _).1 hμ⟩)

end CriticalFK.P53
