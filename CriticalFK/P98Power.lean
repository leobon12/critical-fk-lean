import CriticalFK.S04Statements4
import CriticalFK.P47Tilt

/-! P98: the general vanishing-power lemma, no hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P98

/-- The skeleton's convergence in probability is Mathlib's. -/
theorem inProb_iff {Ω T : Type} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter T}
    {X : T → Ω → ℝ} {Y : Ω → ℝ} :
    S04.InProbability P l X Y ↔ TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ => bot_le) fun t => measure_mono fun ω hω => ?_
    exact (half_lt_self hε).trans_le hω
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h ε hε) (fun _ => bot_le) fun t => measure_mono fun ω hω => show ε ≤ _ from le_of_lt hω

theorem power_sequence {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Ω → ℝ≥0∞} {W : Ω → ℝ≥0∞} {a : ℕ → ℝ} (hV : ∀ n, Measurable (V n))
    (hW : ∀ᵐ ω ∂P, 0 < W ω ∧ W ω < ⊤)
    (hlim : TendstoInMeasure P (fun n ω => (V n ω).toReal) atTop (fun ω => (W ω).toReal))
    (ha : ∀ n, 0 ≤ a n ∧ ∀ᵐ ω ∂P, 0 < V n ω ∧ V n ω < ⊤) (ha0 : Tendsto a atTop (𝓝 0))
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤) (hM : ∀ n, ∫⁻ ω, V n ω ^ q ∂P ≤ C) :
    Tendsto (fun n => ∫ ω, |(V n ω ^ a n).toReal - 1| ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, |((V n ω ^ a n) / (∫⁻ w, V n w ^ a n ∂P)).toReal - 1| ∂P)
      atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun n ω => (V n ω).toReal
  have hX n : Measurable (X n) ∧ ∀ᵐ ω ∂P, 0 < X n ω :=
    ⟨(hV n).ennreal_toReal, (ha n).2.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne⟩
  obtain ⟨h1, h2⟩ := P44.power_error_tendsto P X (fun ω => (W ω).toReal) a hX
    (hW.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne) hlim (fun n => (ha n).1) ha0 hq hC
    (fun n => (lintegral_mono fun ω => by
      rw [ENNReal.toReal_rpow]; exact ENNReal.ofReal_toReal_le).trans (hM n))
  have hraw n : (fun ω => |(V n ω ^ a n).toReal - 1|) = fun ω => |X n ω ^ a n - 1| := by
    funext ω; rw [← ENNReal.toReal_rpow]
  have hmean : Tendsto (fun n => ∫ ω, X n ω ^ a n ∂P) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [h2] with n hn using P44.mean_error_le hn
  refine ⟨by simpa only [hraw] using h1, ?_⟩
  have hu : Tendsto (fun n => 2 * (∫ ω, |X n ω ^ a n - 1| ∂P) / (∫ ω, X n ω ^ a n ∂P))
      atTop (𝓝 0) := by
    have := (h1.const_mul 2).div hmean one_ne_zero
    rw [mul_zero, zero_div] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ hu
  filter_upwards [h2] with n hn
  have hpos := P44.mean_pos hn ((hX n).2.mono fun ω h => Real.rpow_pos_of_pos h (a n))
  have he : (∫⁻ w, V n w ^ a n ∂P).toReal = ∫ ω, X n ω ^ a n ∂P := by
    have h0 ω : 0 ≤ X n ω ^ a n := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have : (∫⁻ w, V n w ^ a n ∂P) = ∫⁻ ω, ENNReal.ofReal (X n ω ^ a n) ∂P := by
      refine lintegral_congr_ae ((ha n).2.mono fun ω h => ?_)
      change V n ω ^ a n = ENNReal.ofReal ((V n ω).toReal ^ a n)
      rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero h.1.ne' h.2.ne)]
    rw [this, ← ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)]
  have e : (fun ω => |((V n ω ^ a n) / (∫⁻ w, V n w ^ a n ∂P)).toReal - 1|) =
      fun ω => |X n ω ^ a n / (∫ ω, X n ω ^ a n ∂P) - 1| := by
    funext ω; rw [ENNReal.toReal_div, he, ← ENNReal.toReal_rpow]
  rw [e]
  exact P44.normalized_error_le hn hpos

theorem VanishingPowerGeneral_of : CriticalFK.S04.VanishingPowerGeneral := by
  intro Ω _ P hP V V₂ a hV _ h2 hlim ha ha0 ⟨q, hq, C, hC, hM⟩
  have hF := ha.and hM
  have hl := inProb_iff.1 hlim
  have key : ∀ γ : ℕ → ℝ, Tendsto γ atTop (𝓝[<] 2) →
      (∀ n, (0 ≤ a (γ n) ∧ ∀ᵐ ω ∂P, 0 < V (γ n) ω ∧ V (γ n) ω < ⊤) ∧ ∫⁻ ω, V (γ n) ω ^ q ∂P ≤ C) → _ :=
    fun γ hγ hv => power_sequence (fun n => hV (γ n)) h2 (hl.comp hγ) (fun n => (hv n).1)
      (ha0.comp hγ) hq hC (fun n => (hv n).2)
  exact ⟨P47.tendsto_nearTwo_of_valid_sequences hF fun γ hγ hv => (key γ hγ hv).1,
    P47.tendsto_nearTwo_of_valid_sequences hF fun γ hγ hv => (key γ hγ hv).2⟩

end CriticalFK.P98
