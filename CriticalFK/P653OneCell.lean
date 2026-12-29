import CriticalFK.P156Uniform
import CriticalFK.S48StatementsFan

/-! P653: the power and the strict loss at every deterministic split. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P653
open S07 S48

/-- Mean occupation cost of a unit cell with target `θ`. -/
def tau (p θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, integratedPower p v ∂cornerLaw (θ, 1 - θ)

/-- The power used below is independent of the fan and its starting window. -/
theorem exists_power : ∃ p : ℝ, 1 < p ∧ p < 2 ∧ 0 < contractionDrift p := by
  obtain ⟨_, p₀, hp₀, hp₂, h⟩ := P156.L5_8a_of
  refine ⟨(p₀ + 2) / 2, by linarith, by linarith, ?_⟩
  exact (h _ (by linarith) (by linarith)).1

lemma split_positive {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (θ, 1 - θ) ∈ F04.positiveQuadrant := ⟨hθ.1, sub_pos.mpr hθ.2⟩

lemma measurable_tau (h : L5_1) (p : ℝ) : Measurable (tau p) := by
  exact (Measure.measurable_lintegral (P156.measurable_integrated p)).comp
    ((P165.measurable_cornerLaw h).comp (measurable_id.prodMk
      (measurable_const.sub measurable_id)))

theorem tau_pos (h : L5_1) (p : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    0 < tau p θ := by
  have hQ := h.2 _ (split_positive hθ)
  have : IsProbabilityMeasure (cornerLaw (θ, 1 - θ)) := hQ.1.1
  change 0 < ∫⁻ v, integratedPower p v ∂cornerLaw (θ, 1 - θ)
  rw [lintegral_pos_iff_support (P156.measurable_integrated p), pos_iff_ne_zero]
  intro hn
  have : ∀ᵐ v ∂cornerLaw (θ, 1 - θ), False := by
    filter_upwards [hQ.2.1, measure_eq_zero_iff_ae_notMem.mp hn] with v hv hn
    exact hn (P156.integrated_pos hv p).ne'
  exact this.exists.elim fun _ hf => hf

/-- The loss has no reciprocal window length in it. -/
theorem one_cell (h : L5_1) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (hc : 0 < contractionDrift p) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    tau p θ < ⊤ ∧
      (∫⁻ v, offspringPower false p v ∂cornerLaw (θ, 1 - θ)) +
        ENNReal.ofReal (contractionDrift p) * tau p θ ≤ 1 := by
  have hb := (P156.moment_bounds h hp₁ hp₂ hc).2.2.2.1 _ (split_positive hθ)
  refine ⟨hb.1, ?_⟩
  have he : (θ, 1 - θ).1 + (θ, 1 - θ).2 = (1 : ℝ) := by ring
  have hb' := hb.2.1
  rw [he] at hb'
  simpa [tau] using hb'

theorem one_cell_strict (h : L5_1) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (hc : 0 < contractionDrift p) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ v, offspringPower false p v ∂cornerLaw (θ, 1 - θ)) < 1 := by
  have hb := (one_cell h hp₁ hp₂ hc hθ).2
  have ht : ENNReal.ofReal (contractionDrift p) * tau p θ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (tau_pos h p hθ).ne'
  have hn := (le_self_add.trans hb).trans_lt (by simp : (1 : ℝ≥0∞) < ⊤)
  exact (ENNReal.lt_add_right hn.ne ht).trans_le hb

end CriticalFK.P653

#print axioms CriticalFK.P653.exists_power
#print axioms CriticalFK.P653.one_cell_strict
