import CriticalFK.P121Grid
import CriticalFK.P639Sides
import CriticalFK.P170CutLaw
import IGBlueprint.Lib.N79_1PosLanRib
import IGBlueprint.Lib.N19_2Geo

/-! P639, part 8: two circle lengths whose labels match, one of them reversed. Their images on the sphere are equal, and an arc between two
labels has the length which the labels say. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical ENNReal

namespace CriticalFK.P639
open S04 (CircleLength boundaryLabel boundaryCircle)

theorem circle_eq : boundaryCircle = Metric.sphere (0 : ℂ) 1 := by
  ext z; exact mem_sphere_zero_iff_norm.symm

theorem base : (-1 : ℂ) ∈ boundaryCircle := P121.base_mem

variable {ν ν' : Measure ℂ} {s : ℝ} {E E' : ℂ → Sph}

theorem label_inj (hs : 0 < s) (H : CircleLength ν s) {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1)
    (h : boundaryLabel ν (-1) t = boundaryLabel ν (-1) u) : t = u := by
  rw [← P91.turn_label hs H base ht, ← P91.turn_label hs H base hu, h]

theorem label_inj' (hs : 0 < s) (H : CircleLength ν s) {t u : ℝ} (h : boundaryLabel ν (-1) t = boundaryLabel ν (-1) u) :
    Int.fract t = Int.fract u := by
  rw [← P91.label_fract, ← P91.label_fract ν _ u] at h
  exact label_inj hs H ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h

theorem label_surj (hs : 0 < s) (H : CircleLength ν s) {z : ℂ} (hz : z ∈ boundaryCircle) : ∃ t, boundaryLabel ν (-1) t = z :=
  ⟨_, P91.label_cdf_turn hs H base hz⟩

theorem map_label (hs : 0 < s) (H : CircleLength ν s) (hE : Measurable E) (a : ℝ) :
    ν.map E = ENNReal.ofReal s • (volume.restrict (Ico (0 : ℝ) 1)).map fun t => E (boundaryLabel ν (-1) (t + a)) := by
  have hm : Measurable fun t : ℝ => boundaryLabel ν (-1) (t + a) :=
    (P91.label_cont hs H base).measurable.comp (measurable_id.add_const a)
  have h1 := P121.law_shift hs H base a
  have h2 : ν = ENNReal.ofReal s • S04.lengthProbability ν := by
    rw [S04.lengthProbability, H.2.1, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_smul]
  conv_lhs => rw [h2, Measure.map_smul _ hE.aemeasurable, ← h1, Measure.map_map hE hm]
  rfl

theorem unit_reflect : (volume.restrict (Ico (0 : ℝ) 1)).map (fun t => 1 - t) = volume.restrict (Ico (0 : ℝ) 1) := by
  have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage (s := Ico (0 : ℝ) 1) measurableSet_Ico
  have h2 : (fun t : ℝ => 1 - t) ⁻¹' Ico 0 1 = Ioc 0 1 := by
    ext t; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h2] at h1
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  rw [h1.map_eq, Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]

/-- **The two sides give one measure on the sphere.** -/
theorem seam (hs : 0 < s) (H : CircleLength ν s) (H' : CircleLength ν' s) (hE : Measurable E) (hE' : Measurable E') {w : ℝ}
    (hm : ∀ t : ℝ, E (boundaryLabel ν (-1) t) = E' (boundaryLabel ν' (-1) (w - t))) : ν.map E = ν'.map E' := by
  rw [map_label hs H hE 0, map_label hs H' hE' (w - 1)]
  have h1 : (fun t => E (boundaryLabel ν (-1) (t + 0))) = (fun t => E' (boundaryLabel ν' (-1) (t + (w - 1)))) ∘ fun t => 1 - t := by
    funext t
    simp only [Function.comp_apply, add_zero, hm t]
    congr 2; ring
  have h2 : Measurable fun t => E' (boundaryLabel ν' (-1) (t + (w - 1))) :=
    hE'.comp ((P91.label_cont hs H' base).measurable.comp (measurable_id.add_const _))
  rw [h1, ← Measure.map_map h2 (by fun_prop), unit_reflect]

theorem seam_rim (hs : 0 < s) (H : CircleLength ν s) (H' : CircleLength ν' s) {w : ℝ}
    (hm : ∀ t : ℝ, E (boundaryLabel ν (-1) t) = E' (boundaryLabel ν' (-1) (w - t))) :
    E '' Metric.sphere 0 1 = E' '' Metric.sphere 0 1 := by
  rw [← circle_eq]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := label_surj hs H hz
    exact ⟨_, P91.label_mem _ base _, (hm t).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := label_surj hs H' hz
    refine ⟨_, P91.label_mem ν base (w - t), ?_⟩
    rw [hm, sub_sub_cancel]

/-- **An arc between two labels.** -/
theorem label_arc (hs : 0 < s) (H : CircleLength ν s) (hE : Measurable E) (hc : ContinuousOn E (Metric.closedBall 0 1))
    (hi : InjOn E (Metric.closedBall 0 1)) (a : ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    let c := Curve.ofFun fun u => E (boundaryLabel ν (-1) (a + v * u))
    c.Simple ∧ c.trace ⊆ E '' Metric.sphere 0 1 ∧ ν.map E c.trace = ENNReal.ofReal (s * v) := by
  intro c
  have hmem : ∀ t, boundaryLabel ν (-1) t ∈ Metric.sphere (0 : ℂ) 1 := fun t => by rw [← circle_eq]; exact P91.label_mem _ base t
  have hcl : ∀ t, boundaryLabel ν (-1) t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => Metric.sphere_subset_closedBall (hmem t)
  have hP : Continuous fun t => E (boundaryLabel ν (-1) t) := hc.comp_continuous (P91.label_cont hs H base) hcl
  have key : ∀ {t u : ℝ}, E (boundaryLabel ν (-1) t) = E (boundaryLabel ν (-1) u) → |t - u| < 1 → t = u := fun {t u} h h1 => by
    have h2 := label_inj' hs H (hi (hcl _) (hcl _) h)
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h2
    rw [hz] at h1
    have h3 : |z| < 1 := by exact_mod_cast h1
    rw [Int.abs_lt_one_iff.1 h3] at hz
    push_cast at hz; linarith
  have hF : ContinuousOn (fun u : ℝ => E (boundaryLabel ν (-1) (a + v * u))) (Icc 0 1) := (hP.comp (by fun_prop : Continuous fun u : ℝ => a + v * u)).continuousOn
  have htr : c.trace = (fun u : ℝ => E (boundaryLabel ν (-1) (a + v * u))) '' Icc 0 1 := by
    have h : ∀ u : unitInterval, (⟨fun u : unitInterval => E (boundaryLabel ν (-1) (a + v * u)), continuousOn_iff_continuous_domRestrict.1 hF⟩ : RawCurve) u =
        (fun u : ℝ => E (boundaryLabel ν (-1) (a + v * u))) u := fun _ => rfl
    show (Curve.ofFun _).trace = _
    rw [Lib.N17_2Chart.ofFun_eq h, Lib.N19_2.trace_ofRaw]
    ext q
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  refine ⟨Lib.N79_1PosLan.simple_ofFun hF fun u hu u' hu' h => ?_, ?_, ?_⟩
  · have h1 := key h (by
      rw [abs_lt]
      constructor <;> nlinarith [hu.1, hu.2, hu'.1, hu'.2, hv.1, hv.2])
    exact mul_left_cancel₀ hv.1.ne' (by linarith)
  · rw [htr]; rintro _ ⟨u, -, rfl⟩; exact ⟨_, hmem _, rfl⟩
  · have hmT : MeasurableSet c.trace := (Lib.N9_8.isClosed_trace c).measurableSet
    have hm : Measurable fun t => E (boundaryLabel ν (-1) (t + a)) := (hP.comp (continuous_id.add continuous_const)).measurable
    rw [map_label hs H hE a, Measure.smul_apply, Measure.map_apply hm hmT, Measure.restrict_apply (hm hmT)]
    have e : (fun t => E (boundaryLabel ν (-1) (t + a))) ⁻¹' c.trace ∩ Ico 0 1 = Icc 0 v := by
      rw [htr]
      ext t
      constructor
      · rintro ⟨⟨u, hu, h⟩, ht⟩
        have h1 := key h (by
          rw [abs_lt]
          constructor <;> nlinarith [hu.1, hu.2, ht.1, ht.2, hv.1, hv.2])
        have h2 : t = v * u := by linarith
        exact ⟨ht.1, by rw [h2]; nlinarith [hu.2, hv.1]⟩
      · intro ht
        refine ⟨⟨t / v, ⟨div_nonneg ht.1 hv.1.le, (div_le_one hv.1).2 ht.2⟩, ?_⟩, ht.1, ht.2.trans_lt hv.2⟩
        show E (boundaryLabel ν (-1) (a + v * (t / v))) = E (boundaryLabel ν (-1) (t + a))
        rw [mul_div_cancel₀ _ hv.1.ne', add_comm]
    rw [e, Real.volume_Icc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul hs.le]

end CriticalFK.P639
