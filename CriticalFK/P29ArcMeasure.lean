import CriticalFK.P29ImageMeasure
import CriticalFK.P29MeasureAC
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- The length measure of the image of a horizontal segment, pulled back
to its parameter interval. -/
def lineLengthMeasure (f : OpenPartialHomeomorph ℂ ℂ) (y a b : ℝ) : Measure ℝ :=
  ((Measure.hausdorffMeasure 1).restrict
    ((fun t : ℝ => f (Complex.mk t y)) '' uIcc a b)).map
    (fun z => (measurableInverse f z).re)

theorem lineLengthMeasure_apply (f : OpenPartialHomeomorph ℂ ℂ) (y a b : ℝ)
    (hsource : ∀ t ∈ uIcc a b, Complex.mk t y ∈ f.source)
    {E : Set ℝ} (hE : MeasurableSet E) :
    lineLengthMeasure f y a b E = Measure.hausdorffMeasure 1
      ((fun t : ℝ => f (Complex.mk t y)) '' (E ∩ uIcc a b)) := by
  have hm : Measurable (fun z => (measurableInverse f z).re) :=
    Complex.measurable_re.comp (measurable_measurableInverse f)
  rw [lineLengthMeasure, Measure.map_apply hm hE, Measure.restrict_apply (hm hE)]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, t, ht, rfl⟩
    refine ⟨t, ⟨?_, ht⟩, rfl⟩
    simpa only [mem_preimage, measurableInverse_apply f (hsource t ht)] using hz
  · rintro ⟨t, ⟨htE, htI⟩, rfl⟩
    refine ⟨?_, t, htI, rfl⟩
    simpa only [mem_preimage, measurableInverse_apply f (hsource t htI)] using htE

theorem isFiniteMeasure_lineLengthMeasure (f : OpenPartialHomeomorph ℂ ℂ) (y a b : ℝ)
    (hfinite : Measure.hausdorffMeasure 1
      ((fun t : ℝ => f (Complex.mk t y)) '' uIcc a b) ≠ ⊤) :
    IsFiniteMeasure (lineLengthMeasure f y a b) := by
  haveI : IsFiniteMeasure ((Measure.hausdorffMeasure 1).restrict
      ((fun t : ℝ => f (Complex.mk t y)) '' uIcc a b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite.lt_top⟩
  exact Measure.isFiniteMeasure_map _ _

/-- Connected sets have Hausdorff length at least the distance between
any two of their points. -/
theorem dist_le_hausdorff_length {S : Set ℂ} (hS : IsPreconnected S)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) :
    ENNReal.ofReal (dist p q) ≤ Measure.hausdorffMeasure 1 S := by
  have hLip : LipschitzWith 1 (dist p) := LipschitzWith.dist_right p
  have hinterval : Icc 0 (dist p q) ⊆ dist p '' S :=
    (hS.image _ hLip.continuous.continuousOn).Icc_subset
      ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  have hh := (measure_mono hinterval).trans
    (hLip.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num) S)
  simpa only [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.coe_one,
    ENNReal.one_rpow, one_mul] using hh

theorem hausdorff_image_uIcc_eq_uIoc (g : ℝ → ℂ) (a b : ℝ) :
    Measure.hausdorffMeasure 1 (g '' uIcc a b) =
      Measure.hausdorffMeasure 1 (g '' uIoc a b) := by
  haveI := Measure.nullSingletonClass_hausdorff ℂ (show (0 : ℝ) < 1 by norm_num)
  have hset : uIcc a b = insert (min a b) (uIoc a b) := by
    ext t
    simp only [uIcc, uIoc, mem_Icc, mem_insert_iff, mem_Ioc]
    constructor
    · rintro ⟨ht, ht'⟩
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact Or.inl heq.symm
      · exact Or.inr ⟨hlt, ht'⟩
    · rintro (rfl | ⟨ht, ht'⟩)
      · exact ⟨le_rfl, min_le_max⟩
      · exact ⟨ht.le, ht'⟩
  rw [hset, Set.image_insert_eq]
  apply le_antisymm
  · exact (measure_union_le {g (min a b)} (g '' uIoc a b)).trans
      (by rw [measure_singleton, zero_add])
  · exact measure_mono (subset_insert _ _)

theorem lineLengthMeasure_increment (f : OpenPartialHomeomorph ℂ ℂ) (y a b : ℝ)
    (hsource : ∀ t ∈ uIcc a b, Complex.mk t y ∈ f.source)
    (hfinite : Measure.hausdorffMeasure 1
      ((fun t : ℝ => f (Complex.mk t y)) '' uIcc a b) ≠ ⊤)
    {c d : ℝ} (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b) :
    dist (f (Complex.mk c y)) (f (Complex.mk d y)) ≤
      (lineLengthMeasure f y a b (uIoc c d)).toReal := by
  let g := fun t : ℝ => f (Complex.mk t y)
  have hcd : uIcc c d ⊆ uIcc a b := uIcc_subset_uIcc hc hd
  have hcont : ContinuousOn g (uIcc c d) := f.continuousOn.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => hsource t (hcd ht))
  have hh := dist_le_hausdorff_length (isPreconnected_uIcc.image g hcont)
    (mem_image_of_mem g left_mem_uIcc) (mem_image_of_mem g right_mem_uIcc)
  rw [hausdorff_image_uIcc_eq_uIoc] at hh
  have hsmall : Measure.hausdorffMeasure 1 (g '' uIoc c d) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono (image_mono (uIoc_subset_uIcc.trans hcd)))
  have hh' := ENNReal.toReal_mono hsmall hh
  rw [lineLengthMeasure_apply f y a b hsource measurableSet_uIoc,
    inter_eq_left.mpr (uIoc_subset_uIcc.trans hcd)]
  simpa only [ENNReal.toReal_ofReal dist_nonneg] using hh'

end CriticalFK.P29
