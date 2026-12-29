import CriticalFK.P52LocLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2

theorem localCircle_shifted_positive_integral {U : Window} {h : Fld U}
    (H : LocalCircleContinuous h) (HC : CircleCeiling h)
    {ι : Type} {l : Filter ι} {a k : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hk : Tendsto k l atTop)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) : ∀ᶠ n in l,
      (∫ z, φ z ∂densityMeasure U (positiveDensity h (a n) (k n))) =
        derivativePair h (a n) φ + k n * additivePair h (a n) φ := by
  obtain ⟨C, hC⟩ := HC (tsupport φ) hφ.1 hφ.2
  filter_upwards [ha.eventually hC, hk.eventually (eventually_ge_atTop C),
    ha.eventually (localCircle_pair_integrable H φ hφ)] with n hc hkn hi
  have hm : Measurable (positiveDensity h (a n) (k n)) := by
    simpa only [Function.comp_def] using (measurable_positiveDensity U (a n) (k n)).comp
      (show Measurable (fun z : ℂ => (h, z)) from measurable_const.prodMk measurable_id)
  rw [densityMeasure_integral hm (positiveDensity_nonneg h (a n) (k n)) hφ.2]
  have he : (fun z => positiveDensity h (a n) (k n) z * φ z) =
      fun z => φ z * (2 * Real.log (1 / a n) - quantumCircle h z (a n)) *
        (a n) ^ 2 * Real.exp (2 * quantumCircle h z (a n)) +
        k n * (φ z * (a n) ^ 2 * Real.exp (2 * quantumCircle h z (a n))) := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · have hp : 0 ≤ k n + 2 * Real.log (1 / a n) - quantumCircle h z (a n) := by
        linarith [hc z hz]
      dsimp [positiveDensity, additiveDensity]
      rw [max_eq_right hp]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [he, integral_add hi.2 (hi.1.const_mul _), integral_const_mul]
  rfl


theorem compact_test_bound {K : Set ℂ} (hK : IsCompact K) {f g : ℂ → ℝ}
    (hf : ContinuousOn f K) (hg : Integrable g) (hg0 : ∀ z, 0 ≤ g z)
    (hfg : ∀ z ∈ K, f z ≤ g z) : (∫ z in K, f z) ≤ ∫ z, g z :=
  (setIntegral_mono_on (hf.integrableOn_compact hK) hg.integrableOn
    hK.measurableSet hfg).trans (setIntegral_le_integral hg (ae_of_all _ hg0))

theorem measurable_negativePair (U : Window) (ε : ℝ) (K : Set ℂ) :
    Measurable (fun h : Fld U => negativePair h ε K) := by
  have hq := (Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := ε))))
  exact (((measurable_const.max (hq.sub measurable_const)).mul_const _).mul
    (hq.const_mul 2).exp).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_variationPair (U : Window) (ε : ℝ) (K : Set ℂ) :
    Measurable (fun h : Fld U => variationPair h ε K) := by
  have hq := (Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := ε))))
  exact ((((measurable_const.sub hq).abs).mul_const _).mul
    (hq.const_mul 2).exp).stronglyMeasurable.integral_prod_right'.measurable

theorem negativePair_nonneg {U : Window} (h : Fld U) (ε : ℝ) (K : Set ℂ) :
    0 ≤ negativePair h ε K := integral_nonneg fun z =>
  mul_nonneg (mul_nonneg (le_max_left _ _) (sq_nonneg _)) (Real.exp_nonneg _)

theorem variationPair_nonneg {U : Window} (h : Fld U) (ε : ℝ) (K : Set ℂ) :
    0 ≤ variationPair h ε K := integral_nonneg fun z =>
  mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _)

theorem localCircle_mass_bounds {U : Window} {h : Fld U}
    (H : LocalCircleContinuous h) (HC : CircleCeiling h)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφ1 : ∀ z ∈ K, φ z = 1) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      negativePair h ε K ≤ ∫ z, φ z ∂scaledMeasure ε h ∧
      variationPair h ε K ≤ (∫ z, φ z ∂positiveMeasure ε h) +
        ∫ z, φ z ∂scaledMeasure ε h := by
  obtain ⟨C, hC⟩ := HC K hK hKU
  filter_upwards [hC, H K hK hKU, H (tsupport φ) hφ.1 hφ.2,
    slowScale_tendsto.eventually (eventually_ge_atTop C)] with ε hceil hq hqφ hk
  let A := additiveDensity h ε
  let R := positiveDensity h ε (slowScale ε)
  let S := fun z => slowScale ε * A z
  have hA : ContinuousOn A K := continuousOn_const.mul (hq.const_mul 2).rexp
  have hS : ContinuousOn S (tsupport φ) :=
    continuousOn_const.mul (continuousOn_const.mul (hqφ.const_mul 2).rexp)
  have hR : ContinuousOn R (tsupport φ) :=
    (continuous_max.comp_continuousOn (continuousOn_const.prodMk
      (continuousOn_const.sub hqφ))).mul (continuousOn_const.mul (hqφ.const_mul 2).rexp)
  have hi (f : ℂ → ℝ) (hf : ContinuousOn f (tsupport φ)) : Integrable (fun z => f z * φ z) := by
    apply P42.integrable_supported hφ.1 (hf.mul φ.continuous.continuousOn)
    intro z hz
    simp only [Pi.mul_apply]
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hS0 z : 0 ≤ S z := mul_nonneg (slowScale_nonneg ε) (additiveDensity_nonneg _ _ _)
  have hR0 z : 0 ≤ R z := positiveDensity_nonneg _ _ _ _
  have hmA : Measurable A := by
    simpa only [Function.comp_def, A] using (measurable_additiveDensity U ε).comp
      (show Measurable (fun z : ℂ => (h, z)) from measurable_const.prodMk measurable_id)
  have hmR : Measurable R := by
    simpa only [Function.comp_def, R] using (measurable_positiveDensity U ε _).comp
      (show Measurable (fun z : ℂ => (h, z)) from measurable_const.prodMk measurable_id)
  change negativePair h ε K ≤ ∫ z, φ z ∂densityMeasure U S ∧
    variationPair h ε K ≤ (∫ z, φ z ∂densityMeasure U R) + ∫ z, φ z ∂densityMeasure U S
  rw [densityMeasure_integral (hmA.const_mul _) hS0 hφ.2,
    densityMeasure_integral hmR hR0 hφ.2]
  constructor
  · have hf : ContinuousOn (fun z => max 0 (quantumCircle h z ε - 2 * Real.log (1 / ε)) * A z) K :=
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk
        (hq.sub continuousOn_const))).mul hA
    have hb := compact_test_bound hK hf (hi S hS)
      (fun z => mul_nonneg (hS0 z) (hφ0 z)) (fun z hz => ?_)
    · simpa only [negativePair, S, A, additiveDensity, mul_assoc] using hb
    · rw [hφ1 z hz, mul_one]
      exact mul_le_mul_of_nonneg_right (max_le (slowScale_nonneg ε) ((hceil z hz).trans hk))
        (additiveDensity_nonneg _ _ _)
  · have hf : ContinuousOn (fun z => |2 * Real.log (1 / ε) - quantumCircle h z ε| * A z) K :=
      (continuousOn_const.sub hq).abs.mul hA
    have hb := compact_test_bound hK hf ((hi R hR).add (hi S hS))
      (fun z => add_nonneg (mul_nonneg (hR0 z) (hφ0 z))
        (mul_nonneg (hS0 z) (hφ0 z))) (fun z hz => ?_)
    · simp only [Pi.add_apply] at hb
      rw [integral_add (hi R hR) (hi S hS)] at hb
      simpa only [variationPair, S, A, additiveDensity, mul_assoc] using hb
    · simp only [Pi.add_apply]
      rw [hφ1 z hz, mul_one, mul_one]
      have hbound : |2 * Real.log (1 / ε) - quantumCircle h z ε| ≤
          max 0 (slowScale ε + 2 * Real.log (1 / ε) - quantumCircle h z ε) + slowScale ε := by
        apply abs_le.mpr
        constructor <;> linarith [le_max_left (0 : ℝ)
          (slowScale ε + 2 * Real.log (1 / ε) - quantumCircle h z ε),
          le_max_right (0 : ℝ) (slowScale ε + 2 * Real.log (1 / ε) - quantumCircle h z ε),
          slowScale_nonneg ε, hceil z hz]
      simpa only [R, S, A, positiveDensity, add_mul] using
        mul_le_mul_of_nonneg_right hbound (additiveDensity_nonneg h ε z)

#print axioms localCircle_mass_bounds
end CriticalFK.P52
