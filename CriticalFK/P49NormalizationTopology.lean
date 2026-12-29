import CriticalFK.P48NormalizationConvergence
import CriticalFK.P48Integration
import CriticalFK.P49Sampling

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P49
open ST2 S01

theorem homogeneous_continuousAt {u v : ℂ} (h : u ≠ 0 ∨ v ≠ 0) :
    ContinuousAt (fun x : ℂ × ℂ => P10.homogeneous x.1 x.2) (u, v) := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := h.resolve_right (not_not.mpr hv)
    have hc : ContinuousAt (fun x : ℂ × ℂ => inversion (pt (x.2 / x.1))) (u, v) :=
      P48.inversion_continuous.continuousAt.comp
        (OnePoint.continuous_coe.continuousAt.comp
          (continuous_snd.continuousAt.div continuous_fst.continuousAt hu))
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hu)] with x hx
    change x.1 ≠ 0 at hx
    rw [← P48.inversion_homogeneous x.2 x.1 (Or.inr hx)]
    simp [P10.homogeneous, hx]
  · apply (OnePoint.continuous_coe.continuousAt.comp
      (continuous_fst.continuousAt.div continuous_snd.continuousAt hv)).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hv)] with x hx
    change x.2 ≠ 0 at hx
    simp [P10.homogeneous, hx, pt]

theorem fractional_continuousAt {A : Type*} [TopologicalSpace A]
    {a b c d : A → ℂ} {z : A → Sphere} {x : A}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x) (hz : ContinuousAt z x)
    (hdet : a x * d x - b x * c x ≠ 0) :
    ContinuousAt (fun y => fractional (a y) (b y) (c y) (d y) (z y)) x := by
  let i := chartIndex (z x)
  have hi := P48.ne_chartPole_chartIndex (z x)
  have hu := (P48.sphereLiftU_continuousAt i hi).comp hz
  have hv := (P48.sphereLiftV_continuousAt i hi).comp hz
  have hn := P48.matrix_pair_ne (a x) (b x) (c x) (d x)
    (P48.sphereLiftU i (z x)) (P48.sphereLiftV i (z x)) hdet (P48.sphereLift_ne i (z x))
  have ht := (homogeneous_continuousAt hn).comp
    (f := fun y : A => (a y * P48.sphereLiftU i (z y) + b y * P48.sphereLiftV i (z y),
      c y * P48.sphereLiftU i (z y) + d y * P48.sphereLiftV i (z y)))
    (((ha.mul hu).add (hb.mul hv)).prodMk ((hc.mul hu).add (hd.mul hv)))
  apply ht.congr_of_eventuallyEq
  filter_upwards [hz.preimage_mem_nhds (isOpen_ne.mem_nhds hi)] with y hy
  dsimp only [Function.comp_def]
  rw [← P48.fractional_homogeneous _ _ _ _ _ _ (P48.sphereLift_ne i (z y)),
    P48.sphereLift_eq i hy]

abbrev DistinctTriple := {p : Fin 3 → Sphere // DistinctMarks p}

theorem continuous_normalizingMap_eval :
    Continuous (fun x : DistinctTriple × Sphere => normalizingMap x.1.val x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let I : Fin 3 → Bool := fun i => chartIndex (x.1.val i)
  have hI : ∀ i, x.1.val i ≠ chartPole (I i) := fun i => P48.ne_chartPole_chartIndex _
  let C := fun y : DistinctTriple × Sphere => P48.normalizationCoefficients I y.1.val
  have hC : ContinuousAt C x := (P48.normalizationCoefficients_continuousAt I hI).comp
    (f := fun y : DistinctTriple × Sphere => y.1.val)
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hs := P48.normalizationCoefficients_spec I x.1.prop hI
  have ht := fractional_continuousAt
    ((continuous_apply 0).continuousAt.comp hC)
    ((continuous_apply 1).continuousAt.comp hC)
    ((continuous_apply 2).continuousAt.comp hC)
    ((continuous_apply 3).continuousAt.comp hC) continuous_snd.continuousAt hs.1
  apply ht.congr_of_eventuallyEq
  have hn : ∀ᶠ y : DistinctTriple × Sphere in 𝓝 x,
      ∀ i, y.1.val i ≠ chartPole (I i) := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      (isOpen_ne.mem_nhds (hI i))
  filter_upwards [hn] with y hy
  exact (P48.normalizationCoefficients_spec I y.1.prop hy).2 y.2

theorem continuous_normalizingMap_inverse_eval :
    Continuous (fun x : DistinctTriple × Sphere => (normalizingMap x.1.val).symm x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let I : Fin 3 → Bool := fun i => chartIndex (x.1.val i)
  have hI : ∀ i, x.1.val i ≠ chartPole (I i) := fun i => P48.ne_chartPole_chartIndex _
  let C := fun y : DistinctTriple × Sphere => P48.normalizationCoefficients I y.1.val
  have hC : ContinuousAt C x := (P48.normalizationCoefficients_continuousAt I hI).comp
    (f := fun y : DistinctTriple × Sphere => y.1.val)
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hs := P48.normalizationCoefficients_spec I x.1.prop hI
  have hdet : C x 3 * C x 0 - (-C x 1) * (-C x 2) ≠ 0 := by
    convert hs.1 using 1 <;> dsimp [C] <;> ring
  have ht := fractional_continuousAt
    ((continuous_apply 3).continuousAt.comp hC)
    ((continuous_apply 1).continuousAt.comp hC).neg
    ((continuous_apply 2).continuousAt.comp hC).neg
    ((continuous_apply 0).continuousAt.comp hC) continuous_snd.continuousAt hdet
  apply ht.congr_of_eventuallyEq
  have hn : ∀ᶠ y : DistinctTriple × Sphere in 𝓝 x,
      ∀ i, y.1.val i ≠ chartPole (I i) := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      (isOpen_ne.mem_nhds (hI i))
  filter_upwards [hn] with y hy
  have hs' := P48.normalizationCoefficients_spec I y.1.prop hy
  have he := P48.fractional_inverse (C y 0) (C y 1) (C y 2) (C y 3) hs'.1
    ((normalizingMap y.1.val).symm y.2)
  rw [← hs'.2, (normalizingMap y.1.val).apply_symm_apply] at he
  exact he.symm

theorem continuous_reembeddedArea :
    Continuous (fun x : SphereProbability × DistinctTriple =>
      reembeddedArea (normalizingMap x.2.val) x.1) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let F : C((SphereProbability × DistinctTriple) × Sphere, ℝ) :=
    ⟨fun x => f ((normalizingMap x.1.2.val).symm x.2),
      f.continuous.comp (continuous_normalizingMap_inverse_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  have he (x : SphereProbability × DistinctTriple) :
      ∫ z, f z ∂reembeddedArea (normalizingMap x.2.val) x.1 = ∫ z, F (x, z) ∂x.1 := by
    rw [reembeddedArea_exact]
    exact integral_map (normalizingMap x.2.val).symm.continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [he]
  exact P48.continuous_integral_compact Prod.fst continuous_fst F

end CriticalFK.P49
