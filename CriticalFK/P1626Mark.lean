import CriticalFK.P1626Dir
import CriticalFK.P54SampleTransport

/-! P1626, part 2: the same with one point sampled from the area. The point changes the law of the shape, but only by
the area measure, and the area measures of the old and of the moved shape have the same null sets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1626
open S01 P321 P54

def areaK : Kernel ShapeSample ℂ := ⟨normalizedCylinderArea, P51.measurable_normalizedCylinderArea⟩

instance : IsFiniteKernel areaK := ⟨1, ENNReal.one_lt_top, P51.normalizedCylinderArea_le_one⟩

theorem planeSample_eq : planeSampleLaw = shapeLaw ⊗ₘ areaK := by
  ext E hE
  rw [planeSampleLaw, Measure.bind_apply hE measurable_planeSampleKernel.aemeasurable, Measure.compProd_apply hE]
  refine lintegral_congr fun ω => ?_
  exact Measure.map_apply measurable_prodMk_left hE

instance : IsFiniteMeasure planeSampleLaw := by rw [planeSample_eq]; infer_instance

/-- Order of the integrals: shape, amplitude or constant, point. -/
theorem sample_ae_iff {N : Set ((ShapeSample × ℂ) × ℝ)} (hN : MeasurableSet N) :
    (∀ᵐ q ∂planeSampleLaw.prod gam, q ∉ N) ↔
      ∀ᵐ p ∂shapeLaw.prod gam, ∀ᵐ x ∂areaK p.1, ((p.1, x), p.2) ∉ N := by
  have m1 : Measurable fun q : (ShapeSample × ℝ) × ℂ => ((q.1.1, q.2), q.1.2) := by fun_prop
  have hM : MeasurableSet {p : ShapeSample × ℝ | ∀ᵐ x ∂areaK p.1, ((p.1, x), p.2) ∉ N} := by
    have h := Kernel.measurable_kernel_prodMk_left (κ := areaK.comap (Prod.fst : ShapeSample × ℝ → _) measurable_fst)
      (m1 hN)
    have h2 := h (measurableSet_singleton 0)
    convert h2 using 1
    ext p
    simp only [mem_ofPred_eq, ae_iff, not_not]
    rfl
  rw [Measure.ae_prod_iff_ae_ae hM, Measure.ae_prod_iff_ae_ae hN.compl, planeSample_eq]
  have h3 : MeasurableSet {p : ShapeSample × ℂ | ∀ᵐ c ∂gam, (p, c) ∉ N} := by
    have h2 := measurable_measure_prodMk_left (ν := gam) hN (measurableSet_singleton 0)
    convert h2 using 1
    ext p
    simp only [mem_ofPred_eq, ae_iff, not_not]
    rfl
  rw [Measure.ae_compProd_iff h3]
  refine eventually_congr (Eventually.of_forall fun ω => ?_)
  have m2 : Measurable fun q : ℂ × ℝ => ((ω, q.1), q.2) := by fun_prop
  exact Measure.ae_ae_comm (p := fun x c => ((ω, x), c) ∉ N) (m2 hN).compl

theorem null_back {g : ℂ → ℝ} (hg : Continuous g) {ω : ShapeSample} {u : ℝ} (h : Good ω) (h' : Good (move g u ω))
    {B : Set ℂ} (h0 : areaK (move g u ω) B = 0) : areaK ω B = 0 := by
  have e1 : criticalCylinderMeasure (move g u ω) B = 0 := by
    change ((criticalTotal (move g u ω))⁻¹ • criticalCylinderMeasure (move g u ω)) B = 0 at h0
    rw [Measure.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ENNReal.inv_ne_zero.2 h'.2.2.2.ne)
  rw [criticalMeasure_move hg h.1, withDensity_apply_eq_zero' (by
    have := hg.measurable
    fun_prop)] at e1
  have e2 : {z | ENNReal.ofReal (Real.exp (2 * (u * g z))) ≠ 0} ∩ B = B := by
    refine inter_eq_right.2 fun z _ => ?_
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [e2] at e1
  change ((criticalTotal ω)⁻¹ • criticalCylinderMeasure ω) B = 0
  rw [Measure.smul_apply, e1, smul_zero]

/-- What holds for almost every shape with a point and an independent constant holds for the moved shape with the same
point and the OLD constant. -/
theorem marked_ae (hE : S01.E2_1) {g : PlaneTest} (hd : IsDirection g) {Q : (ShapeSample × ℂ) × ℝ → Prop}
    (h : ∀ᵐ q ∂planeSampleLaw.prod gam, Q q) :
    ∀ᵐ q ∂planeSampleLaw.prod gam, Q ((move g q.2 q.1.1, q.1.2), oldC q.1.1) := by
  have hg : Continuous g := g.continuous
  set N := toMeasurable (planeSampleLaw.prod gam) {q | ¬ Q q} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : (planeSampleLaw.prod gam) N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 h
  have hT : Measurable fun q : (ShapeSample × ℂ) × ℝ => ((move g q.2 q.1.1, q.1.2), oldC q.1.1) :=
    (((measurable_move hg).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd).prodMk
      (measurable_oldC.comp measurable_fst.fst)
  have key : ∀ᵐ q ∂planeSampleLaw.prod gam, q ∉ (fun q : (ShapeSample × ℂ) × ℝ =>
      ((move g q.2 q.1.1, q.1.2), oldC q.1.1)) ⁻¹' N := by
    rw [sample_ae_iff (hT hN)]
    have h1 := (sample_ae_iff hN).1 (measure_eq_zero_iff_ae_notMem.1 hN0)
    have h2 : ∀ᵐ p ∂shapeLaw.prod gam, Good p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_good hE)
    set M := toMeasurable (shapeLaw.prod gam) {p | ¬ ((∀ᵐ x ∂areaK p.1, ((p.1, x), p.2) ∉ N) ∧ Good p.1)} with hM
    have hM0 : (shapeLaw.prod gam) M = 0 := by
      rw [hM, measure_toMeasurable]; exact ae_iff.1 (h1.and h2)
    filter_upwards [pair_ae hE hd (measurableSet_toMeasurable _ _) (measure_eq_zero_iff_ae_notMem.1 hM0), h2] with p hp hp2
    have h3 : (∀ᵐ x ∂areaK (move g p.2 p.1), ((move g p.2 p.1, x), oldC p.1) ∉ N) ∧ Good (move g p.2 p.1) := by
      by_contra hc
      exact hp (subset_toMeasurable _ _ hc)
    exact ae_iff.2 (null_back hg hp2 h3.2 (ae_iff.1 h3.1))
  filter_upwards [key] with q hq
  by_contra hc
  exact hq (subset_toMeasurable _ _ hc)

end CriticalFK.P1626
