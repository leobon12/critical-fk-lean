import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Transfer of weak convergence through close couplings. The bounded
Lipschitz form of portmanteau needs no completeness assumption on the metric.
This is the argument of `IGBlueprint.Lib.N8_2Couple`, specialized to the
project's bounded-continuous-test formulation and without Polishness. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma coupled_lipschitz_integral {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ ν : Measure X} {γ : Measure (X × X)} [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν)
    (F : BoundedContinuousFunction X ℝ) {K : ℝ≥0} (hK : LipschitzWith K F)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤
      K * ρ + 2 * ‖F‖ * γ.real {p | ρ ≤ dist p.1 p.2} := by
  let B : Set (X × X) := {p | ρ ≤ dist p.1 p.2}
  have hmB : MeasurableSet B := measurableSet_le measurable_const measurable_dist
  have hm : Measurable F := F.continuous.measurable
  have hi1 : Integrable (fun p : X × X => F p.1) γ :=
    Integrable.of_bound (hm.comp measurable_fst).aestronglyMeasurable ‖F‖
      (.of_forall fun p => F.norm_coe_le_norm p.1)
  have hi2 : Integrable (fun p : X × X => F p.2) γ :=
    Integrable.of_bound (hm.comp measurable_snd).aestronglyMeasurable ‖F‖
      (.of_forall fun p => F.norm_coe_le_norm p.2)
  have hiB : Integrable (B.indicator (1 : X × X → ℝ)) γ :=
    (integrable_const _).indicator hmB
  have hb (p : X × X) : |F p.1 - F p.2| ≤
      K * ρ + 2 * ‖F‖ * B.indicator (1 : X × X → ℝ) p := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      simp only [Pi.one_apply, mul_one]
      have h := (abs_sub (F p.1) (F p.2)).trans
        (add_le_add (F.norm_coe_le_norm p.1) (F.norm_coe_le_norm p.2))
      nlinarith [mul_nonneg K.coe_nonneg hρ]
    · rw [indicator_of_notMem hp, mul_zero, add_zero]
      have hd : dist p.1 p.2 ≤ ρ := (not_le.mp hp).le
      simpa only [Real.dist_eq] using (hK.dist_le_mul p.1 p.2).trans
        (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  rw [← h1, ← h2, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    ← integral_sub hi1 hi2]
  calc
    _ ≤ ∫ p, |F p.1 - F p.2| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ p, ((K : ℝ) * ρ + 2 * ‖F‖ * B.indicator (1 : X × X → ℝ) p) ∂γ :=
      integral_mono (hi1.sub hi2).abs
        ((integrable_const _).add (hiB.const_mul _)) hb
    _ = _ := by
      rw [integral_add (integrable_const _) (hiB.const_mul _), integral_const,
        integral_const_mul, integral_indicator_one hmB, probReal_univ, one_smul]

theorem weakLimit_of_couplings {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ μ' : ℕ → Measure X} {ν : Measure X}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (hc : ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = μ n ∧ γ.map Prod.snd = μ' n ∧
        γ.real {p | ρ ≤ dist p.1 p.2} ≤ η)
    (h : S03.WeakLimit μ' ν) : S03.WeakLimit μ ν := by
  let _ (n) := hμ n
  let μp : ℕ → ProbabilityMeasure X := fun n => ⟨μ n, hμ n⟩
  let νp : ProbabilityMeasure X := ⟨ν, inferInstance⟩
  suffices H : Tendsto μp atTop (𝓝 νp) from
    ⟨fun _ => inferInstance, inferInstance,
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb ⟨K, hK⟩
  let F : BoundedContinuousFunction X ℝ := ⟨⟨f, hK.continuous⟩, hb⟩
  have hd : Tendsto (fun n => (∫ x, F x ∂μ n) - ∫ x, F x ∂μ' n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ρ := ε / (2 * ((K : ℝ) + 1))
    let η := ε / (4 * (‖F‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hρb : (K : ℝ) * ρ < ε / 2 := by
      dsimp [ρ]
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [K.coe_nonneg]
    have hηb : 2 * ‖F‖ * η < ε / 2 := by
      dsimp [η]
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg F]
    filter_upwards [hc ρ hρ η hη] with n ⟨γ, hγ, h1, h2, he⟩
    let _ := hγ
    have H := coupled_lipschitz_integral h1 h2 F hK hρ.le
    rw [Real.dist_eq, sub_zero]
    calc
      _ ≤ (K : ℝ) * ρ + 2 * ‖F‖ * γ.real {p | ρ ≤ dist p.1 p.2} := H
      _ ≤ (K : ℝ) * ρ + 2 * ‖F‖ * η := by gcongr
      _ < ε := by linarith
  simpa [F, μp, νp] using hd.add (h.2.2 F)

end CriticalFK.P162
