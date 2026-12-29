import CriticalFK.P52Circle
import CriticalFK.P47Probability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2

def additiveDensity {U : Window} (h : Fld U) (ε : ℝ) (z : ℂ) : ℝ :=
  ε ^ 2 * Real.exp (2 * quantumCircle h z ε)

def positiveDensity {U : Window} (h : Fld U) (ε k : ℝ) (z : ℂ) : ℝ :=
  max 0 (k + 2 * Real.log (1 / ε) - quantumCircle h z ε) * additiveDensity h ε z

def densityMeasure (U : Window) (f : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict (points U)).withDensity (fun z => ENNReal.ofReal (f z))

theorem additiveDensity_nonneg {U : Window} (h : Fld U) (ε : ℝ) (z : ℂ) :
    0 ≤ additiveDensity h ε z := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)

theorem positiveDensity_nonneg {U : Window} (h : Fld U) (ε k : ℝ) (z : ℂ) :
    0 ≤ positiveDensity h ε k z :=
  mul_nonneg (le_max_left _ _) (additiveDensity_nonneg h ε z)

theorem measurable_additiveDensity (U : Window) (ε : ℝ) :
    Measurable (fun p : Fld U × ℂ => additiveDensity p.1 ε p.2) := by
  have hq := (Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := ε))))
  exact (hq.const_mul 2).exp.const_mul _

theorem measurable_positiveDensity (U : Window) (ε k : ℝ) :
    Measurable (fun p : Fld U × ℂ => positiveDensity p.1 ε k p.2) := by
  have hq := (Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := ε))))
  exact (measurable_const.max (measurable_const.sub hq)).mul (measurable_additiveDensity U ε)

theorem measurable_densityMeasure {Ω : Type} [MeasurableSpace Ω] (U : Window)
    {f : Ω → ℂ → ℝ} (hf : Measurable (fun p : Ω × ℂ => f p.1 p.2)) :
    Measurable (fun ω => densityMeasure U (f ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [densityMeasure, withDensity_apply _ hB]
  exact hf.ennreal_ofReal.lintegral_prod_right'

theorem densityMeasure_restrict {U : Window} {K : Set ℂ}
    (hK : MeasurableSet K) (hKU : K ⊆ points U) (f : ℂ → ℝ) :
    (densityMeasure U f).restrict K =
      (volume.restrict K).withDensity (fun z => ENNReal.ofReal (f z)) := by
  rw [densityMeasure, restrict_withDensity hK, Measure.restrict_restrict hK,
    inter_eq_left.mpr hKU]

theorem densityMeasure_integral {U : Window} {f : ℂ → ℝ} (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) {φ : ℂ → ℝ} (hφ : tsupport φ ⊆ points U) :
    (∫ z, φ z ∂densityMeasure U f) = ∫ z, f z * φ z := by
  rw [densityMeasure, integral_dens hf h0]
  exact integral_restrict_tsupport (tsupport_mul_subset_right.trans hφ) volume

theorem densityMeasure_finite {U : Window} {f : ℂ → ℝ}
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U)
    (hf : ContinuousOn f K) : densityMeasure U f K < ⊤ := by
  rw [← Measure.restrict_apply_univ, densityMeasure_restrict hK.measurableSet hKU,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (le_abs_self (f z))).trans_eq
    (by simp only [← Real.norm_eq_abs, ofReal_norm_eq_enorm])).trans_lt
    (hf.integrableOn_compact hK).hasFiniteIntegral

theorem circle_continuous_compact {U : Window} {h : Fld U}
    (H : CirclePatch h (points U)) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContinuousOn (fun z => quantumCircle h z ε) K := by
  obtain ⟨δ, hδ, hc, -⟩ := H K hKU hK
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hp he
  exact hc.comp (f := fun z : ℂ => (z, ε))
    (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz, hp, he⟩)

theorem density_locFin {U : Window} {h : Fld U} (H : CirclePatch h (points U))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (k : ℕ → ℝ) :
    LocFin (points U) (fun n => densityMeasure U (fun z => k n * additiveDensity h (a n) z)) ∧
    LocFin (points U) (fun n => densityMeasure U (positiveDensity h (a n) (k n))) := by
  constructor <;> intro K hK hKU <;>
    filter_upwards [ha.eventually (circle_continuous_compact H hK hKU)] with n hn
  · exact densityMeasure_finite hK hKU
      (continuousOn_const.mul (continuousOn_const.mul (hn.const_mul 2).rexp))
  · apply densityMeasure_finite hK hKU
    have hp : ContinuousOn (fun z => max 0 (k n + 2 * Real.log (1 / a n) -
        quantumCircle h z (a n))) K :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub hn))
    exact hp.mul (continuousOn_const.mul (hn.const_mul 2).rexp)

theorem additive_integral {U : Window} (h : Fld U) (ε : ℝ)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    (∫ z, φ z ∂densityMeasure U (additiveDensity h ε)) = additivePair h ε φ := by
  have hm : Measurable (additiveDensity h ε) := by
    simpa only [Function.comp_def] using (measurable_additiveDensity U ε).comp
      (show Measurable (fun z : ℂ => (h, z)) from measurable_const.prodMk measurable_id)
  rw [densityMeasure_integral hm (additiveDensity_nonneg h ε) hφ.2]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp [additiveDensity]; ring

theorem scaled_additive_integral {U : Window} (h : Fld U) (ε k : ℝ)
    (hk : 0 ≤ k) (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    (∫ z, φ z ∂densityMeasure U (fun z => k * additiveDensity h ε z)) =
      k * additivePair h ε φ := by
  have hm : Measurable (additiveDensity h ε) := by
    simpa only [Function.comp_def] using (measurable_additiveDensity U ε).comp
      (show Measurable (fun z : ℂ => (h, z)) from measurable_const.prodMk measurable_id)
  rw [densityMeasure_integral (hm.const_mul k)
    (fun z => mul_nonneg hk (additiveDensity_nonneg h ε z)) hφ.2]
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← additive_integral h ε φ hφ,
    densityMeasure_integral hm (additiveDensity_nonneg h ε) hφ.2]

theorem shifted_positive_integral {U : Window} {h : Fld U}
    (H : CirclePatch h (points U)) (HC : CircleCeiling h)
    {a k : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (hk : Tendsto k atTop atTop)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) : ∀ᶠ n in atTop,
      (∫ z, φ z ∂densityMeasure U (positiveDensity h (a n) (k n))) =
        derivativePair h (a n) φ + k n * additivePair h (a n) φ := by
  obtain ⟨C, hC⟩ := HC (tsupport φ) hφ.1 hφ.2
  filter_upwards [ha.eventually hC, hk.eventually (eventually_ge_atTop C),
    ha.eventually (P42.pair_integrable H φ hφ)] with n hc hkn hi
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

#print axioms shifted_positive_integral
end CriticalFK.P52
