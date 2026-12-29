import CriticalFK.P110Trans
import CriticalFK.P110Centre
import MoT.S24N15AA
import MoT.S09B1A

/-! P110: the centre of the disk field is `0`, almost surely, for all parameters up to the critical one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04

theorem hat_strict {d : ℝ} (hd : 0 ≤ d) : ∀ᵐ b ∂twoSided, Continuous (hat 2 d b) ∧ hat 2 d b 0 = 0 ∧
    ∀ x, x ≠ 0 → hat 2 d b x < 0 := by
  have h1 := S04L2.ae_condPosLaw two_pos hd
  rw [← S04B1.map_rPath] at h1
  have h2 := ae_of_ae_map (S04B1.measurable_rPath 2 d).aemeasurable h1
  have q2 : ∀ {p : (Fin 3 → MoT.HalfPath) → Prop}, (∀ᵐ b ∂Measure.pi fun _ => wiener, p b) → ∀ᵐ b ∂twoSided, p b.2.1 := fun h =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h)
  have q3 : ∀ {p : (Fin 3 → MoT.HalfPath) → Prop}, (∀ᵐ b ∂Measure.pi fun _ => wiener, p b) → ∀ᵐ b ∂twoSided, p b.2.2 := fun h =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)
  filter_upwards [q2 h2, q3 h2] with b a a'
  have a0 : condPos 2 d b.2.1 0 = 0 := a.1
  have a0' : condPos 2 d b.2.2 0 = 0 := a'.1
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · unfold hat
    refine Continuous.if_le ((continuous_condPos 2 d b.2.2).comp (by fun_prop)).neg
      ((continuous_condPos 2 d b.2.1).comp (by fun_prop)).neg continuous_const continuous_id fun x hx => ?_
    rw [← hx]; simp [a0, a0']
  · simp [hat, a0']
  · unfold hat
    split_ifs with h
    · exact neg_neg_of_pos (a'.2 _ (Real.toNNReal_pos.2 (lt_of_le_of_ne h hx.symm)))
    · exact neg_neg_of_pos (a.2 _ (Real.toNNReal_pos.2 (by linarith [not_le.1 h])))

theorem drift_nonneg {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) : 0 ≤ drift γ := by
  have e : drift γ = (2 - γ) * (2 + γ) / (2 * γ) := by unfold drift Q QuantumZipper.Qc; field_simp; ring
  rw [e]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- **The centre of the disk field**, for any additive constant. -/
theorem centre_zero {γ : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2) (c : StripNoise → ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    Nice (IGBlueprint.shift (stripShape γ ω) (c ω)) ∧ S05.fieldGauge (IGBlueprint.shift (stripShape γ ω) (c ω)) = 0 := by
  have h1 : ∀ᵐ ω ∂stripNoiseLaw, Continuous (hat 2 (drift γ) ω.1) ∧ hat 2 (drift γ) ω.1 0 = 0 ∧
      ∀ x, x ≠ 0 → hat 2 (drift γ) ω.1 x < 0 :=
    Measure.quasiMeasurePreserving_fst.ae (hat_strict (drift_nonneg h0 h2))
  have h3 : ∀ᵐ ω ∂stripNoiseLaw, LatGood ω.2 := Measure.quasiMeasurePreserving_snd.ae ae_latGood
  filter_upwards [h1, h3] with ω hω hl
  have hc : Continuous fun x => hat 2 (drift γ) ω.1 x + c ω := hω.1.add continuous_const
  have hc' : Continuous fun z : ℂ => hat 2 (drift γ) ω.1 z.re := hω.1.comp Complex.continuous_re
  have e : IGBlueprint.shift (stripShape γ ω) (c ω) = S03F1.comp quantumStrip Complex.exp ω.2 +
      regular quantumStrip fun z => hat 2 (drift γ) ω.1 z.re + c ω := by
    unfold IGBlueprint.shift stripShape
    rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont hc'.continuousOn) (S03S2.loc_cont continuousOn_const)]
  have ht : ∀ u, S05.transverseAverage (IGBlueprint.shift (stripShape γ ω) (c ω)) u = hat 2 (drift γ) ω.1 u + c ω := fun u => by
    rw [e]; exact transverse_eq hl hc u
  refine nice_of_eq ?_
  have hg : IsGreatest (range (S05.transverseAverage (IGBlueprint.shift (stripShape γ ω) (c ω)))) (c ω) := by
    refine ⟨⟨0, by rw [ht, hω.2.1, zero_add]⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [ht]
    rcases eq_or_ne u 0 with rfl | hu
    · rw [hω.2.1, zero_add]
    · linarith [hω.2.2 u hu]
  ext u
  simp only [tops, mem_ofPred_eq, mem_singleton_iff, hg.csSup_eq, ht]
  constructor
  · intro h; by_contra hu; linarith [hω.2.2 u hu]
  · rintro rfl; rw [hω.2.1, zero_add]

end CriticalFK.P110
