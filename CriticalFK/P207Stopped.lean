import CriticalFK.P207Inserted
import IGBlueprint.Lib.N4_1Loc

/-! Completing the inserted-kernel clauses from the single actual
stopped-law identity. The analytic construction of the density and that
identity are not asserted by this file. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set IGBlueprint
open scoped ENNReal

namespace CriticalFK.P207
open S10

theorem restrictField_trans {U V W : Window} (hWV : W ≤ V) (hVU : V ≤ U)
    (f : Fld U) : restrictField W (restrictField V f) = restrictField W f := by
  ext φ
  rw [Lib.N2_3R.restrictField_apply hWV,
    Lib.N2_3R.restrictField_apply hVU,
    Lib.N2_3R.restrictField_apply (hWV.trans hVU)]
  congr 1
  ext z
  simp [Lib.N2_3R.asTest_eq hVU, Lib.N2_3R.asTest_eq hWV,
    Lib.N2_3R.asTest_eq (hWV.trans hVU), Lib.N2_3R.incl,
    TestFunction.monoCLM_apply, hVU, hWV, hWV.trans hVU]

theorem oldStopped_withDensity
    (Q : Measure DoubleSample) [IsFiniteMeasure Q]
    (r : PairRecord) (d : ProtectedChange) (S : PrefixStop)
    (R : Fld (outerCollar r d) → ℝ≥0∞) (hR : Measurable R)
    (hread : AEMeasurable
      (fun x : DoubleSample =>
        (S.cut x.arm, restrictField (comparisonWindow r d) x.lift))
      (Q.restrict {x | SafeCut r d S x.arm})) :
    oldStopped (Q.withDensity (fun x => R (restrictField (outerCollar r d) x.lift)))
      r d S =
    (oldStopped Q r d S).withDensity
      (fun z => R (restrictField (outerCollar r d) z.2)) := by
  have hOC : outerCollar r d ≤ comparisonWindow r d := le_sup_right
  have hw : Measurable (fun z : Curve × Fld (comparisonWindow r d) =>
      R (restrictField (outerCollar r d) z.2)) :=
    hR.comp ((Lib.N2_3R.measurable_restrictField hOC).comp measurable_snd)
  unfold oldStopped
  rw [restrict_withDensity']
  have h := map_withDensity_of_aemeasurable _ _ hread _ hw
  simpa only [restrictField_trans hOC le_top] using h

theorem oldStopped_isFiniteMeasure
    (Q : Measure DoubleSample) [IsFiniteMeasure Q]
    (r : PairRecord) (d : ProtectedChange) (S : PrefixStop) :
    IsFiniteMeasure (oldStopped Q r d S) := by
  unfold oldStopped
  infer_instance

theorem newStopped_isFiniteMeasure
    (r : PairRecord) (d : ProtectedChange) (hd : d.word.ready) (S : PrefixStop) :
    IsFiniteMeasure (newStopped r d S) := by
  letI : IsProbabilityMeasure (paired 4 d.word) :=
    Lib.N4_1.isProbabilityMeasure_paired (by norm_num) hd.1
  unfold newStopped
  infer_instance

/-- Once one field tilt gives all the actual stopped joint laws, the
selected inserted kernels automatically have density `c(a) R` for the
same `R`. No separate comparison of inserted Gaussian densities is a
premise. The field marginal and readout hypotheses are stated explicitly. -/
theorem SingleTilt_of_stopped_transport
    (Q : Measure DoubleSample) [IsFiniteMeasure Q]
    (r : PairRecord) (d : ProtectedChange) (hd : d.word.ready)
    (R : Fld (outerCollar r d) → ℝ≥0∞) (hR : Measurable R)
    (hfield : AEMeasurable
      (fun x : DoubleSample => restrictField (comparisonWindow r d) x.lift) Q)
    (hmarg : Q.map (fun x => restrictField (comparisonWindow r d) x.lift) = oldBase r d)
    (hpos : ∀ᵐ h ∂oldBase r d,
      0 < R (restrictField (outerCollar r d) h) ∧
        R (restrictField (outerCollar r d) h) < ∞)
    (hbase : newBase r d = (oldBase r d).withDensity
      (fun h => R (restrictField (outerCollar r d) h)))
    (hread : ∀ S : PrefixStop, S.Valid → AEMeasurable
      (fun x : DoubleSample =>
        (S.cut x.arm, restrictField (comparisonWindow r d) x.lift))
      (Q.restrict {x | SafeCut r d S x.arm}))
    (hstop : ∀ S : PrefixStop, S.Valid →
      oldStopped (Q.withDensity
        (fun x => R (restrictField (outerCollar r d) x.lift))) r d S =
        newStopped r d S) :
    SingleTilt Q r d R := by
  refine ⟨hR, hpos, hbase, fun S hS => ?_⟩
  letI := oldStopped_isFiniteMeasure Q r d S
  letI := newStopped_isFiniteMeasure r d hd S
  refine ⟨insertedKernel_disintegrates _, insertedKernel_disintegrates _, hstop S hS, ?_⟩
  have hOC : outerCollar r d ≤ comparisonWindow r d := le_sup_right
  have hw : Measurable (fun h : Fld (comparisonWindow r d) =>
      R (restrictField (outerCollar r d) h)) :=
    hR.comp (Lib.N2_3R.measurable_restrictField hOC)
  apply inserted_rnDeriv_of_joint_tilt _ _ _ hw
  · have ha : ∀ᵐ x ∂Q,
        0 < R (restrictField (outerCollar r d)
          (restrictField (comparisonWindow r d) x.lift)) := by
      apply ae_of_ae_map (p := fun h : Fld (comparisonWindow r d) =>
        0 < R (restrictField (outerCollar r d) h)) hfield
      rw [hmarg]
      exact hpos.mono fun _ h => h.1
    exact (ae_map_iff (hread S hS)
      (measurableSet_lt measurable_const (hw.comp measurable_snd))).2
      (ae_restrict_of_ae ha)
  · exact (hstop S hS).symm.trans (oldStopped_withDensity Q r d S R hR (hread S hS))

end CriticalFK.P207
