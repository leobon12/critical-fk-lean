import CriticalFK.P03SampledCompletionAgreement
import CriticalFK.P46ChartReads
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Reading a normalized completion without choosing distinguished marks.
The averaging below is constant almost surely on every law of interest. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2

local instance averageSphereMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance averageSphereCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

def completionRead (M : HMinusOne → SphereDistance)
    (x : HMinusOne × (Fin 3 → Sphere)) : SphereDistance :=
  spherePullback (normalizingMap x.2).symm
    (M (recoordinate 2 x.1 (normalizingMap x.2)))

theorem measurable_completionRead {M : HMinusOne → SphereDistance} (hM : Measurable M) :
    Measurable (completionRead M) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro xy
  have hm := hM.comp P46.measurable_normalizing_recoordinate
  have hx : Measurable (fun p : HMinusOne × (Fin 3 → Sphere) =>
      (normalizingMap p.2).symm xy.1) :=
    P49.measurable_normalizingMap_inverse.comp (measurable_snd.prodMk measurable_const)
  have hy : Measurable (fun p : HMinusOne × (Fin 3 → Sphere) =>
      (normalizingMap p.2).symm xy.2) :=
    P49.measurable_normalizingMap_inverse.comp (measurable_snd.prodMk measurable_const)
  exact continuous_eval.measurable.comp (hm.prodMk (hx.prodMk hy))

def completionSampleLaw (A : HMinusOne → Measure Sphere) (H : HMinusOne) :
    Measure (Fin 3 → Sphere) :=
  S01.iidSamples 3 (probabilityVersion (A H) : Measure Sphere)

instance completionSampleLaw_probability (A : HMinusOne → Measure Sphere) (H : HMinusOne) :
    IsProbabilityMeasure (completionSampleLaw A H) := by
  unfold completionSampleLaw
  infer_instance

theorem measurable_completionSampleLaw {A : HMinusOne → Measure Sphere} (hA : Measurable A) :
    Measurable (completionSampleLaw A) :=
  (P48.measurable_iidSamples 3).comp (P11.measurable_probabilityVersion.comp hA)

def averagedCompletion (A : HMinusOne → Measure Sphere) (M : HMinusOne → SphereDistance)
    (H : HMinusOne) : SphereDistance :=
  ∫ p, completionRead M (H, p) ∂completionSampleLaw A H

theorem measurable_averagedCompletion {A : HMinusOne → Measure Sphere}
    {M : HMinusOne → SphereDistance} (hA : Measurable A) (hM : Measurable M) :
    Measurable (averagedCompletion A M) := by
  let κ : Kernel HMinusOne (Fin 3 → Sphere) :=
    ⟨completionSampleLaw A, measurable_completionSampleLaw hA⟩
  letI : IsMarkovKernel κ := ⟨fun H => completionSampleLaw_probability A H⟩
  exact ((measurable_completionRead hM).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ)).measurable

theorem averagedCompletion_eq {A : HMinusOne → Measure Sphere}
    {M : HMinusOne → SphereDistance} {H : HMinusOne} {c : SphereDistance}
    (h : ∀ᵐ p ∂completionSampleLaw A H, completionRead M (H, p) = c) :
    averagedCompletion A M H = c := by
  unfold averagedCompletion
  rw [integral_congr_ae h, integral_const]
  simp

theorem completionRead_eq {M : HMinusOne → SphereDistance} {H : HMinusOne}
    {p : Fin 3 → Sphere} {c : SphereDistance}
    (h : ∀ x y, M (recoordinate 2 H (normalizingMap p)) (x, y) =
      c (normalizingMap p x, normalizingMap p y)) :
    completionRead M (H, p) = c := by
  ext xy
  change M _ ((normalizingMap p).symm xy.1, (normalizingMap p).symm xy.2) = _
  rw [h]
  simp

theorem completionRead_recoordinate (M : HMinusOne → SphereDistance)
    (H : HMinusOne) (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    (p : Fin 3 → Sphere) (hp : DistinctMarks p) :
    completionRead M (recoordinate 2 H f, fun i => f.symm (p i)) =
      spherePullback f (completionRead M (H, p)) := by
  have hn := P46.normalizingMap_comp f hf
    (p := fun i => f.symm (p i)) (f.symm.injective.comp hp)
  have he : (normalizingMap (fun i => f.symm (p i))).trans f = normalizingMap p := by
    have heq : (fun i => f (f.symm (p i))) = p := by
      funext i
      exact f.apply_symm_apply (p i)
    rw [heq] at hn
    exact hn.symm
  have hr := P46.recoordinate_comp H f (normalizingMap (fun i => f.symm (p i))) hf
    (P46.normalizingMap_mobius _)
  rw [he] at hr
  have hi (z : Sphere) : (normalizingMap (fun i => f.symm (p i))).symm z =
      (normalizingMap p).symm (f z) := by
    apply (normalizingMap p).injective
    rw [← he]
    simp
  ext xy
  change M (recoordinate 2 (recoordinate 2 H f) _) (_, _) = M _ (_, _)
  rw [hr, hi, hi]
  rfl

theorem averagedCompletion_recoordinate_of_ae
    {A : HMinusOne → Measure Sphere} {M : HMinusOne → SphereDistance}
    (hM : Measurable M) (H : HMinusOne) (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    [IsProbabilityMeasure (A H)]
    (hA : A (recoordinate 2 H f) = (A H).map f.symm)
    (hp : ∀ᵐ p ∂S01.iidSamples 3 (A H), DistinctMarks p)
    (c : SphereDistance)
    (hc : ∀ᵐ p ∂S01.iidSamples 3 (A H), completionRead M (H, p) = c) :
    averagedCompletion A M (recoordinate 2 H f) = spherePullback f c := by
  haveI : IsProbabilityMeasure (A (recoordinate 2 H f)) := by
    rw [hA]
    infer_instance
  apply averagedCompletion_eq
  rw [completionSampleLaw, P48.probabilityVersion_coe, hA,
    ← P46.iidSamples_map (A H) f.symm f.symm.continuous.measurable 3]
  have hm : Measurable (fun p : Fin 3 → Sphere => fun i => f.symm (p i)) :=
    measurable_pi_iff.mpr fun i => f.symm.continuous.measurable.comp (measurable_pi_apply i)
  apply (ae_map_iff hm.aemeasurable ?_).mpr
  · filter_upwards [hp, hc] with p hp hc
    rw [completionRead_recoordinate M H f hf p hp, hc]
  · exact measurableSet_eq_fun ((measurable_completionRead hM).comp
      (measurable_const.prodMk measurable_id)) measurable_const

end CriticalFK.P03
