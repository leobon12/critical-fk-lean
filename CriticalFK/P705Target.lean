import CriticalFK.P705Paint
import CriticalFK.P705Sides
import CriticalFK.I01StatementsActualFamilies

/-! P705: the coloured auxiliary field is drawn from the `MarkedTarget` alone (state, loops, central loop, height, colour
bit), by one kernel for the ordinary maps and for the surfaces. In the chart of the marks the first mark is 0. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

/-- `paintSample` in the chart of the marks: loop and bit from the target. -/
def paintTarget (v : MarkedTarget) (w : S10.WallSample) : S10.WallSample :=
  if wallBlue v.2.1.1 (pt 0) w ↔ v.2.1.2 = true then w else flipSample w

theorem paintTarget_measurable : Measurable fun p : MarkedTarget × S10.WallSample => paintTarget p.1 p.2 := by
  have h1 := P589.Colours.wallBlue_measurable (L := fun p : MarkedTarget × S10.WallSample => p.1.2.1.1)
    (p := fun _ => pt 0) (w := Prod.snd) (by fun_prop) measurable_const measurable_snd
  have h2 : MeasurableSet {p : MarkedTarget × S10.WallSample | p.1.2.1.2 = true} :=
    (by fun_prop : Measurable fun p : MarkedTarget × S10.WallSample => p.1.2.1.2) (measurableSet_singleton true)
  exact Measurable.ite (h1.iff h2) measurable_snd (P589.Colours.flipSample_measurable.comp measurable_snd)

def targetKernel : Kernel MarkedTarget S10.WallSample :=
  (Kernel.deterministic id measurable_id ×ₖ fieldCompanionKernel.comap Prod.fst measurable_fst).map
    fun p => paintTarget p.1 p.2

instance [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel targetKernel :=
  Kernel.IsMarkovKernel.map _ paintTarget_measurable

theorem targetKernel_apply [IsSFiniteKernel fieldCompanionKernel] (v : MarkedTarget) :
    targetKernel v = (fieldCompanionKernel v.1).map (paintTarget v) := by
  rw [targetKernel, Kernel.map_apply _ paintTarget_measurable, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map paintTarget_measurable (by exact measurable_prodMk_left)]
  rfl

theorem gauge_first {y : S09.SphereSample} (h : ST2.DistinctMarks y.2) : gaugeMap .marks y (y.2 0) = pt 0 := by
  rw [gaugeMap_marks, ← (ST2.normalizingMap_spec h).2 0]
  exact (ST2.normalizingMap y.2).symm_apply_apply _

theorem targetKernel_eq [IsSFiniteKernel fieldCompanionKernel] {s : S09.SphereMarked} (h : ST2.DistinctMarks s.1.2) (t : ℝ) :
    targetKernel (markedTarget s t) = paintedKernel .marks s := by
  rw [targetKernel_apply, paintedKernel_apply]
  congr 1
  funext w
  unfold paintTarget paintSample
  rw [gauge_first h]
  simp [markedTarget, gaugeLoop]

theorem distinct_sample : ∀ᵐ y ∂S09.sphereSamplingLaw, ST2.DistinctMarks y.2 := by
  have := P513.resampling.joint_probability
  rw [P513.sampling_eq]
  refine (ae_map_iff ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd).aemeasurable
    (measurable_snd P49.isOpen_distinctMarks.measurableSet)).2 ?_
  exact Measure.quasiMeasurePreserving_fst.ae P513.resampling.distinct

variable {Ω : Type} [MeasurableSpace Ω]

theorem target_painted [IsMarkovKernel fieldCompanionKernel] (μ : Measure Ω) [SFinite μ] {S : Ω → S09.SphereMarked}
    (hS : Measurable S) {t : Ω → ℝ} (hd : ∀ᵐ ω ∂μ, ST2.DistinctMarks (S ω).1.2)
    (ht : Measurable fun ω => markedTarget (S ω) (t ω)) :
    μ ⊗ₘ (paintedKernel .marks).comap S hS = μ ⊗ₘ targetKernel.comap _ ht :=
  Measure.compProd_congr (hd.mono fun ω h => by
    rw [Kernel.comap_apply, Kernel.comap_apply, targetKernel_eq h])

theorem ordinary_distinct {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    ∀ᵐ ω ∂x.law, ST2.DistinctMarks (x.limit ω).1.2 := by
  have h : ∀ᵐ v ∂ordinaryContinuumClass, ST2.DistinctMarks v.1.1.2 := Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_of_ae (P192.marked_of_sample distinct_sample))
  exact ae_of_ae_map (hx.2.2.2.1.prodMk hx.2.2.2.2.1).aemeasurable (hx.2.2.2.2.2.1.ae_le h)

theorem surface_distinct {y : RawSurfaceData Ω} (hy : IsSurface .free y) :
    ∀ᵐ ω ∂y.primary.law, ST2.DistinctMarks (y.sphere ω).1.2 := by
  have h : ∀ᵐ v ∂pairContinuumClass, ST2.DistinctMarks v.1.1.2 := Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_of_ae (P192.marked_of_sample distinct_sample))
  exact ae_of_ae_map (hy.1.2.1.prodMk hy.1.2.2.1).aemeasurable (hy.1.2.2.2.1.ae_le h)

theorem markedTarget_measurable : Measurable fun q : S09.SphereMarked × ℝ => markedTarget q.1 q.2 := by
  refine ((P589.gaugeTarget_measurable .marks).comp measurable_fst.fst).prodMk
    ((((P589.Colours.gaugeLoop_measurable .marks).comp measurable_fst).prodMk ?_).prodMk measurable_snd)
  refine measurable_to_bool ?_
  convert (measurable_fst : Measurable (Prod.fst : S09.SphereMarked × ℝ → _)) P589.Colours.markBlue_measurable using 1
  ext q; simp

/-- The field of an ordinary extraction is drawn from its target. -/
theorem ordinary_target_law [IsMarkovKernel fieldCompanionKernel] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    ordinaryFieldLaw x = x.law ⊗ₘ targetKernel.comap (fun ω => markedTarget (x.limit ω) (x.height ω))
      (markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)) := by
  have : IsProbabilityMeasure x.law := hx.2.1
  rw [ordinaryFieldLaw_painted x hx.2.2.2.1]
  exact target_painted x.law hx.2.2.2.1 (ordinary_distinct hx) _

/-- The field of a surface is drawn from its target, by the same kernel. -/
theorem surface_target_law [IsMarkovKernel fieldCompanionKernel] {y : RawSurfaceData Ω} (hy : IsSurface .free y)
    [IsProbabilityMeasure y.primary.law] :
    surfaceLaw .marks y = y.primary.law ⊗ₘ targetKernel.comap (fun ω => markedTarget (y.sphere ω) (y.height ω))
      (markedTarget_measurable.comp (hy.1.2.1.prodMk hy.1.2.2.1)) := by
  rw [surfaceLaw_painted .marks y hy.1.2.1]
  exact target_painted y.primary.law hy.1.2.1 (surface_distinct hy) _

end CriticalFK.P705
