import CriticalFK.F04MarkovIntegral
import CriticalFK.F04ExitMeasurability
import QLE.SdPath
import InteractingSLE.Stochastic.Martingale.OptionalSampling

/-! # Adapted integrals along the raw càdlàg path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Markov

def driftIntegral (g : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), g (z + w.val r.toNNReal)

lemma observable_progressive {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {g : (ℝ × ℝ) → ℝ} (hg : Continuous g) (z : ℝ × ℝ) :
    IsStronglyProgressive 𝓕 (fun t w => g (z + w.val t)) := by
  apply InteractingSLE.isStronglyProgressive_of_rightContinuous
  · intro t
    exact (hg.measurable.comp (measurable_const.add (h𝓕.adapted t))).stronglyMeasurable
  · intro w t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    exact (w.property.continuous_comp
      (hg.comp (continuous_const.add continuous_id))).isRightContinuous t

lemma driftIntegral_adapted {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {g : (ℝ × ℝ) → ℝ} (hg : Continuous g) (z : ℝ × ℝ) :
    Adapted 𝓕 (driftIntegral g z) :=
  QLE.Sd.adapted_timeIntegral (observable_progressive h𝓕 hg z)

lemma driftIntegral_bound {g : (ℝ × ℝ) → ℝ} {C : ℝ} (hC : ∀ q, |g q| ≤ C)
    (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) : |driftIntegral g z t w| ≤ C * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (C := C)
    (f := fun r => g (z + w.val r.toNNReal)) (fun r _ => hC _)
  simpa [driftIntegral, Real.norm_eq_abs] using h

lemma driftIntegral_integrable {P : Measure CadlagPath} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {g : (ℝ × ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ q, |g q| ≤ C)
    (z : ℝ × ℝ) (t : ℝ≥0) : Integrable (driftIntegral g z t) P :=
  Semigroup.bounded_integrable ((driftIntegral_adapted h𝓕 hg z t).mono (𝓕.le t) le_rfl)
    (driftIntegral_bound hC z t)

lemma driftIntegral_continuous {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {g : (ℝ × ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ q, |g q| ≤ C)
    (z : ℝ × ℝ) (w : CadlagPath) : Continuous (fun t => driftIntegral g z t w) :=
  QLE.Sd.continuous_timeIntegral (observable_progressive h𝓕 hg z) (fun _ _ => hC _) w

lemma driftIntegral_sub {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {g : (ℝ × ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ q, |g q| ≤ C)
    (z : ℝ × ℝ) (w : CadlagPath) (s t : ℝ≥0) :
    driftIntegral g z t w - driftIntegral g z s w =
      ∫ r in (s : ℝ)..(t : ℝ), g (z + w.val r.toNNReal) :=
  QLE.Sd.timeIntegral_sub (observable_progressive h𝓕 hg z) (fun _ _ => hC _) w s t

lemma measurable_real_observable {g : (ℝ × ℝ) → ℝ} (hg : Measurable g) (z : ℝ × ℝ) :
    Measurable (fun p : ℝ × CadlagPath => g (z + p.2.val p.1.toNNReal)) := by
  exact hg.comp (measurable_const.add (measurable_cadlag_evaluation.comp
    (measurable_snd.prodMk measurable_fst.real_toNNReal)))

theorem integral_time_swap {P : Measure CadlagPath} [IsFiniteMeasure P]
    {g : (ℝ × ℝ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ q, |g q| ≤ C)
    (z : ℝ × ℝ) (s t : ℝ) :
    (∫ r in s..t, (∫ w, g (z + w.val r.toNNReal) ∂P)) =
      ∫ w, (∫ r in s..t, g (z + w.val r.toNNReal)) ∂P := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc s t)) := by
    change IsFiniteMeasure (volume.restrict (Ioc (min s t) (max s t)))
    infer_instance
  apply intervalIntegral_integral_swap
  exact Semigroup.bounded_integrable (measurable_real_observable hg z) fun p => hC _

#print axioms driftIntegral_adapted
#print axioms driftIntegral_continuous
#print axioms integral_time_swap

end CriticalFK.F04.Markov
