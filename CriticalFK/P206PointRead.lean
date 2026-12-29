import CriticalFK.P206SlitFullKernel
import IGBlueprint.Lib.N25_5BankProbe
import IGBlueprint.Lib.N18_1FinEnds
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurable point readings of harmonic distributions and of kernel means.
The probes are fixed before the geometric observation is sampled. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
namespace CriticalFK.P206
open S10 Lib.N25_5BankProbe

def meanProbe (z : ℂ) (n : ℕ) : PlaneTest :=
  meanTest z (by positivity : 0 < 1 / ((n : ℝ) + 1)) (subset_univ _)

def pointRead (T : PlaneField) (z : ℂ) : ℝ :=
  limUnder atTop (fun n => T (meanProbe z n))

theorem measurable_pointRead (z : ℂ) : Measurable (fun T => pointRead T z) :=
  (StronglyMeasurable.limUnder fun n =>
    (LQGMetric.measurable_distOn_apply (meanProbe z n)).stronglyMeasurable).measurable

theorem meanProbe_support (z : ℂ) (n : ℕ) :
    tsupport (meanProbe z n) ⊆ closedBall z (1 / ((n : ℝ) + 1)) :=
  tsupport_meanTest z _ _

theorem meanProbe_eventually_inside {O : Set ℂ} (hO : IsOpen O)
    {z : ℂ} (hz : z ∈ O) :
    ∀ᶠ n : ℕ in atTop, closedBall z (1 / ((n : ℝ) + 1)) ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO z hz
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
  exact (closedBall_subset_ball hn).trans hεO

theorem meanProbe_integral {O : Set ℂ} (hO : IsOpen O) {m : ℂ → ℝ}
    (hm : Harmonic O m) (z : ℂ) (n : ℕ)
    (hB : closedBall z (1 / ((n : ℝ) + 1)) ⊆ O) :
    (∫ w, m w * meanProbe z n w) = m z := by
  let V : Window := ⟨O, hO⟩
  exact integral_meanTest (V := V) hm z (by positivity) hB

theorem pointRead_eq {O : Set ℂ} (hO : IsOpen O) {m : ℂ → ℝ}
    {T : PlaneField} (hm : Harmonic O m) (hr : Represents T O m)
    {z : ℂ} (hz : z ∈ O) : pointRead T z = m z := by
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [meanProbe_eventually_inside hO hz] with n hn
  rw [hr _ ((meanProbe_support z n).trans hn)]
  exact (meanProbe_integral hO hm z n hn).symm

def kernelPointRead {A : Type} [MeasurableSpace A]
    (K : Kernel A PlaneField) (a : A) (z : ℂ) : ℝ :=
  limUnder atTop (fun n => ∫ T, T (meanProbe z n) ∂K a)

theorem measurable_kernelPointRead {A : Type} [MeasurableSpace A]
    (K : Kernel A PlaneField) [IsSFiniteKernel K] (z : ℂ) :
    Measurable (fun a => kernelPointRead K a z) :=
  (StronglyMeasurable.limUnder fun n =>
    (LQGMetric.measurable_distOn_apply (meanProbe z n)).stronglyMeasurable.integral_kernel
      (κ := K)).measurable

theorem gff_test_mean {U : Window} {m : ℂ → ℝ}
    (hU : LQGMetric.ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    (φ : Test U) :
    (∫ T, T φ ∂gffLaw U m) = ∫ z, m z * φ z := by
  have hg := Lib.N25_2.gff_gffLaw hU hm
  let := hg.1
  have h := hg.2.2.centered φ
  rw [integral_sub (Lib.N26_1Fin.gff_integrable hg φ) (integrable_const _),
    integral_const] at h
  simpa [sub_eq_zero] using h

theorem mean_of_restricted_gff {U : Window} {m : ℂ → ℝ}
    (hU : LQGMetric.ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    {ν : Measure PlaneField}
    (hν : ν.map (restrictField U) = gffLaw U m)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points U) :
    (∫ T, T φ ∂ν) = ∫ z, m z * φ z := by
  have he : (asTest U φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ hφ
  have ht : asTest ⊤ (asTest U φ) = φ := by
    ext z
    rw [Lib.N2_3.coe_asTest _ ((asTest U φ).tsupport_subset.trans le_top), he]
  have h := integral_map (μ := ν) (f := fun T : Fld U => T (asTest U φ))
    (Lib.N25_2.measurable_restrictField le_top).aemeasurable
    (LQGMetric.measurable_distOn_apply _).aestronglyMeasurable
  simp only [Lib.N2_3R.restrictField_apply le_top, ht] at h
  rw [← h, hν, gff_test_mean hU hm, he]

theorem kernelPointRead_eq {A : Type} [MeasurableSpace A]
    (K : Kernel A PlaneField) {a : A} {U : Window} {m : ℂ → ℝ}
    (hU : LQGMetric.ZBAdmissible U) (hm : Harmonic (points U) m)
    (hν : (K a).map (restrictField U) = gffLaw U m)
    {z : ℂ} (hz : z ∈ points U) : kernelPointRead K a z = m z := by
  have hmi : LocallyIntegrableOn m (points U) :=
    (show ContinuousOn m (points U) from fun w hw =>
      (hm w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn U.isOpen.measurableSet
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [meanProbe_eventually_inside U.isOpen hz] with n hn
  rw [mean_of_restricted_gff hU hmi hν _ ((meanProbe_support z n).trans hn)]
  exact (meanProbe_integral U.isOpen hm z n hn).symm

theorem slitMean_harmonic {a : ArcData} (ha : a.arc.Simple) :
    Harmonic (points (slitWindow a.arc)) (slitMean a) := by
  have hf := (P204.slitChart_spec_of_simple ha).1
  have he : slitMean a = fun z => integerHeight a.level + heightGap -
      (P204.halfCoord (slitChart a.arc) z).arg := funext (P204.slitMean_eq a)
  rw [he, P204.slitWindow_points]
  intro z hz
  exact (InnerProductSpace.harmonicAt_const _).sub
    (Lib.N18_1Fin.arg_harm ((P204.halfCoord_diff hf).analyticAt
      ((hf.1.2.1.1.preimage OnePoint.continuous_coe).mem_nhds hz))
      (P204.halfCoord_spec hf hz).1)

theorem kernelPointRead_slit {K : Kernel ArcData PlaneField} {a : ArcData}
    (ha : a.arc.Simple)
    (hK : (K a).map (restrictField (slitWindow a.arc)) =
      gffLaw (slitWindow a.arc) (slitMean a)) :
    ∀ z ∈ points (slitWindow a.arc), kernelPointRead K a z = slitMean a z :=
  fun _ hz => kernelPointRead_eq K (P204.slitWindow_admissible ha)
    (slitMean_harmonic ha) hK hz

end CriticalFK.P206
