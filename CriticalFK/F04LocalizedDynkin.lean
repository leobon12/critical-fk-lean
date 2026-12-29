import CriticalFK.F04StoppedPowerLimits
import CriticalFK.F04RightContDynkin
import CriticalFK.F04BoxExit

/-! # Dynkin's formula for the singular killed powers at compact exit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup CriticalFK.F04.Markov

theorem stopped_power_dynkin_tendsto {P : Measure CadlagPath} [IsFiniteMeasure P]
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (z : ℝ × ℝ)
    {τ : CadlagPath → ℝ≥0} (hm : Measurable τ) {T : ℝ≥0} (hT : ∀ w, τ w ≤ T)
    (hp : ∀ᵐ w ∂P, ∀ t < τ w, z + w.val t ∈ Icc a b ×ˢ Icc a b)
    (ho : ∀ᵐ w ∂P, a ≤ (z + w.val (τ w)).1 ∨ a ≤ (z + w.val (τ w)).2) :
    Tendsto (fun n => ∫ w, dynkin (powerApprox k n) z (τ w) w ∂P) atTop
      (𝓝 (∫ w, dynkin (killedPower k) z (τ w) w ∂P)) := by
  obtain ⟨B, _, hB⟩ := drift_powerApprox_uniform_bound k (b := b) ha T
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (a ^ k)⁻¹ + B)
  · exact .of_forall fun n =>
      (measurable_stopped_dynkin (powerApprox_contDiff k n).continuous.measurable hm z).aestronglyMeasurable
  · filter_upwards [hB] with n hn
    filter_upwards [hp, ho] with w hw hwo
    change |powerApprox k n (z + w.val (τ w)) -
      driftIntegral (pairGenerator (powerApprox k n)) z (τ w) w| ≤ _
    exact (abs_sub _ _).trans (add_le_add (powerApprox_line_bound k n ha hwo)
      (hn w z (τ w) (hT w) hw))
  · exact integrable_const _
  · filter_upwards [hp] with w hw
    exact (tendsto_powerApprox k (z + w.val (τ w))).sub (drift_powerApprox_tendsto k ha hw)

theorem raw_stopped_power_mean {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (z : ℝ × ℝ)
    {τ : CadlagPath → ℝ≥0} (hm : Measurable τ)
    (hτ : IsStoppingTime 𝓕.rightCont (fun w => (τ w : WithTop ℝ≥0)))
    {T : ℝ≥0} (hT : ∀ w, τ w ≤ T)
    (hp : ∀ᵐ w ∂P, ∀ t < τ w, z + w.val t ∈ Icc a b ×ˢ Icc a b)
    (ho : ∀ᵐ w ∂P, a ≤ (z + w.val (τ w)).1 ∨ a ≤ (z + w.val (τ w)).2) :
    (∫ w, dynkin (killedPower k) z (τ w) w ∂P) = killedPower k z := by
  letI := hP.1
  have he (n : ℕ) := raw_stopped_compact_mean hP h𝓕
    (powerApprox_contDiff k n) (powerApprox_compact k n) z hτ hT
  apply tendsto_nhds_unique (stopped_power_dynkin_tendsto k ha z hm hT hp ho)
  simpa only [he] using tendsto_powerApprox k z

theorem boxExit_power_mean {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (k : ℕ) {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) :
    (∫ w, dynkin (killedPower k) z (boxExit z a b T w) w ∂P) = killedPower k z := by
  have h𝓕 := Markov.raw_increment_filtration hP
  apply raw_stopped_power_mean hP h𝓕 k ha z (measurable_boxExit h𝓕 z a b T)
    (boxExit_stopping h𝓕 z a b T) (boxExit_le z a b T)
    (ae_of_all _ fun w t ht => boxExit_before z a b T w ht)
  filter_upwards [raw_boxExit_overshoot hP hz T] with w hw
  exact hw _ le_rfl

lemma drift_killed_harmonic_zero {w : CadlagPath} {z : ℝ × ℝ} {a b : ℝ}
    (ha : 0 < a) {τ : ℝ≥0} (hp : ∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    driftIntegral (pairGenerator (killedPower 2)) z τ w = 0 := by
  change (∫ r in (0 : ℝ)..(τ : ℝ), pairGenerator (killedPower 2) (z + w.val r.toNNReal)) = 0
  apply (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  filter_upwards [ae_interior_times hp] with r hr hmem
  have hb := hr hmem
  exact killed_harmonic_generator ⟨ha.trans_le hb.1.1, ha.trans_le hb.2.1⟩

theorem boxExit_harmonic_mean {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    (∫ w, killedPower 2 (z + w.val (boxExit z a b T w)) ∂P) = killedPower 2 z := by
  have h := boxExit_power_mean hP 2 ha hz T
  have he (w : CadlagPath) : dynkin (killedPower 2) z (boxExit z a b T w) w =
      killedPower 2 (z + w.val (boxExit z a b T w)) := by
    rw [dynkin, drift_killed_harmonic_zero ha (fun t ht => boxExit_before z a b T w ht), sub_zero]
  simpa only [he] using h

#print axioms raw_stopped_power_mean
#print axioms boxExit_harmonic_mean

end CriticalFK.F04.Localization
