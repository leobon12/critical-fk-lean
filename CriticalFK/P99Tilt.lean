import CriticalFK.P99Codes
import CriticalFK.S04Statements4
import CriticalFK.P90StripLaw
import CriticalFK.P98Power
import CriticalFK.P53Shift
import CriticalFK.P42Subsequence
import CriticalFK.P47Vague

/-! P99: the tilt disappears in the limit; limits along sequences; the scaling of the two masses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

theorem sub_near : ∀ᶠ γ : ℝ in 𝓝[<] 2, Subcritical γ := by
  have h : √(8 / 3 : ℝ) < 2 := by
    rw [Real.sqrt_lt' two_pos]; norm_num
  filter_upwards [Ioo_mem_nhdsLT h] with γ hγ using hγ

theorem sub_mem {γ : ℝ} (h : Subcritical γ) : γ ∈ Ioo (0 : ℝ) 2 := P90.sub_mem h

/-- A limit from below is a limit along subsequences of sequences of subcritical parameters. -/
theorem tendsto_of_sequences {E : Type} [TopologicalSpace E] {G : ℝ → E} {a : E}
    (H : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[<] 2) → (∀ n, Subcritical (u n)) →
      ∃ ms : ℕ → ℕ, Tendsto (fun n => G (u (ms n))) atTop (𝓝 a)) : Tendsto G (𝓝[<] 2) (𝓝 a) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually sub_near)
  obtain ⟨ms, hms⟩ := H (fun n => u (n + N)) (hu.comp (tendsto_add_atTop_nat N)) fun n => hN _ (Nat.le_add_left _ _)
  exact ⟨fun n => ms n + N, hms⟩

/-- The density of the disk law. -/
def dens (γ : ℝ) (ω : StripNoise) : ℝ := (perimeterPower γ ω / perimeterMoment γ).toReal

theorem measurable_dens (γ : ℝ) : Measurable (dens γ) := ((P90.measurable_power γ).div_const _).ennreal_toReal

theorem dens_fin {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ ω ∂stripNoiseLaw, perimeterPower γ ω / perimeterMoment γ < ⊤ := by
  have h := sub_mem hγ
  have h1 := P90.moment_pos h
  filter_upwards [ae_lt_top (P90.measurable_power γ) (show ∫⁻ ω, perimeterPower γ ω ∂stripNoiseLaw ≠ ⊤ from h1.2.ne)] with ω hω
  exact ENNReal.div_lt_top hω.ne h1.1.ne'

theorem integral_tilt {γ : ℝ} (hγ : Subcritical γ) (F : StripNoise → ℝ) :
    ∫ ω, F ω ∂diskTilt γ = ∫ ω, dens γ ω * F ω ∂stripNoiseLaw :=
  integral_withDensity_eq_integral_toReal_smul ((P90.measurable_power γ).div_const _) (dens_fin hγ) F

theorem integrable_dens {γ : ℝ} (hγ : Subcritical γ) : Integrable (dens γ) stripNoiseLaw := by
  have h := P90.tilt_probability (sub_mem hγ)
  refine integrable_toReal_of_lintegral_ne_top ((P90.measurable_power γ).div_const _).aemeasurable ?_
  have := h.measure_univ
  rw [diskTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [this]; exact ENNReal.one_ne_top

/-- **The tilt disappears**: bounded observations which converge almost surely. -/
theorem tilt_limit (hT : Tendsto (fun γ => ∫ ω, |dens γ ω - 1| ∂stripNoiseLaw) (𝓝[<] (2:ℝ)) (𝓝 0))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[<] 2)) (hs : ∀ n, Subcritical (u n)) {F : ℕ → StripNoise → ℝ}
    {F₀ : StripNoise → ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) stripNoiseLaw) {C : ℝ} (hC : ∀ n ω, |F n ω| ≤ C)
    (hlim : ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun n => F n ω) atTop (𝓝 (F₀ ω))) :
    Tendsto (fun n => ∫ ω, F n ω ∂diskTilt (u n)) atTop (𝓝 (∫ ω, F₀ ω ∂stripNoiseLaw)) := by
  have hi : ∀ n, Integrable (F n) stripNoiseLaw := fun n =>
    Integrable.of_bound (hF n) C (ae_of_all _ fun ω => hC n ω)
  have h1 : Tendsto (fun n => ∫ ω, F n ω ∂stripNoiseLaw) atTop (𝓝 (∫ ω, F₀ ω ∂stripNoiseLaw)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) hF (integrable_const C)
      (fun n => ae_of_all _ fun ω => hC n ω) hlim
  have hd : ∀ n, Integrable (fun ω => dens (u n) ω - 1) stripNoiseLaw := fun n =>
    (integrable_dens (hs n)).sub (integrable_const 1)
  have hp : ∀ n, Integrable (fun ω => (dens (u n) ω - 1) * F n ω) stripNoiseLaw := fun n =>
    (hd n).mul_bdd (c := C) (hF n) (ae_of_all _ fun ω => hC n ω)
  have h2 : Tendsto (fun n => ∫ ω, (dens (u n) ω - 1) * F n ω ∂stripNoiseLaw) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (∫ ω, |dens (u n) ω - 1| ∂stripNoiseLaw) * C) (fun n => ?_)
      (by simpa using (hT.comp hu).mul_const C)
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hd n).abs.mul_const C) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC n ω) (abs_nonneg _)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  rw [integral_tilt (hs n), ← integral_add (hi n) (hp n)]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

theorem tilt_of_vanishing (h : U4_2_vanishing_tilt) :
    Tendsto (fun γ => ∫ ω, |dens γ ω - 1| ∂stripNoiseLaw) (𝓝[<] (2:ℝ)) (𝓝 0) := h.2.2.1

/-! ## The masses of a shifted field -/

theorem stripArea_shift (γ : ℝ) (h : StripField) (c : ℝ) :
    stripArea γ (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • S04.stripArea γ h := by
  unfold S04.stripArea
  split_ifs with h2
  · rw [h2]; exact P53.criticalChaos_shift h c
  · exact P53.normalizedChaos_shift γ h c

theorem measurable_stripArea (γ : ℝ) : Measurable (S04.stripArea γ) := by
  unfold S04.stripArea
  split_ifs with h2
  · exact P47.measurable_criticalChaos _
  · exact P47.measurable_normalizedChaos γ _

theorem measurable_shapeArea (γ : ℝ) : Measurable (shapeArea γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp ((measurable_stripArea γ).comp (P90.measurable_stripShape γ))

theorem exp_shift {γ : ℝ} (hγ : 0 < γ) {ℓ v : ℝ} (hℓ : 0 < ℓ) (hv : 0 < v) (k : ℝ) :
    Real.exp (k * γ * (2 / γ * Real.log (ℓ / v))) = (ℓ / v) ^ (2 * k) := by
  rw [Real.rpow_def_of_pos (div_pos hℓ hv)]
  congr 1
  field_simp

theorem exp_area {γ : ℝ} (hγ : 0 < γ) {ℓ : ℝ} (hℓ : 0 < ℓ) {V : ℝ≥0∞} (hV : 0 < V ∧ V < ⊤) :
    Real.exp (γ * perimeterShift γ ℓ V) = (ℓ / V.toReal) ^ 2 := by
  have h := exp_shift hγ hℓ (ENNReal.toReal_pos hV.1.ne' hV.2.ne) 1
  rw [one_mul, mul_one] at h
  rw [perimeterShift, h]
  norm_cast

theorem exp_length {γ : ℝ} (hγ : 0 < γ) {ℓ : ℝ} (hℓ : 0 < ℓ) {V : ℝ≥0∞} (hV : 0 < V ∧ V < ⊤) :
    Real.exp (γ / 2 * perimeterShift γ ℓ V) = ℓ / V.toReal := by
  have h := exp_shift hγ hℓ (ENNReal.toReal_pos hV.1.ne' hV.2.ne) (1 / 2)
  rw [show 1 / 2 * γ = γ / 2 by ring, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact h

end CriticalFK.P99
