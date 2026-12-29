import CriticalFK.I01StatementsTop
import CriticalFK.I01TopCalibration
import CriticalFK.I01StatementsCommonPackage

/-! Proved logical glue, with only CLOSED named propositions as hypotheses.
No assertion about an arbitrary owner-supplied experiment is assumed here. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.I01

/-- The target is exactly ST4.T1_2, including its normalization remark. -/
theorem T1_2_of (h1 : T1_1) (hf : FiniteSetup)
    (hj : JointUniversality) (hn : MetricNormalization) : ST4.T1_2 :=
  ST4.T1_2_of h1 hf hj hn

theorem JointUniversality_of (h1 : T1_1) (hf : FiniteSetup)
    (hfinite : FiniteLawIdentification) (htarget : TargetLawIdentification)
    (hmesh : MeshProjection) (hcal : L11_15) : JointUniversality := by
  intro ξ D hD
  obtain ⟨a, hpos, hzero, hweak⟩ := hcal ξ D hD
  have hm : ST4.TargetMeasurable (ST4.criticalMetric D) :=
    (h1.2.2.2.2.2.1 ξ D hD).2.1
  have hw : S03.WeakLimit
      (fun k => ((ST4.finiteRandom (ST4.size k) ((a k).toNNReal)).law :
        Measure ST3.JointWithMesh))
      (ST4.targetLaw (ST4.criticalMetric D) : Measure ST3.JointWithMesh) := by
    have he : (fun k => S22.finiteJointMeasure (ST4.size k) ((a k).toNNReal)) =
        (fun k => ((ST4.finiteRandom (ST4.size k) ((a k).toNNReal)).law :
          Measure ST3.JointWithMesh)) :=
      funext fun k => hfinite hf (ST4.size k) ((a k).toNNReal)
    change S03.WeakLimit
      (fun k => S22.finiteJointMeasure (ST4.size k) ((a k).toNNReal)) _ at hweak
    rw [he, htarget h1 ξ D hD] at hweak
    exact hweak
  have ht : Tendsto
      (fun k => (ST4.finiteRandom (ST4.size k) ((a k).toNNReal)).law)
      atTop (𝓝 (ST4.targetLaw (ST4.criticalMetric D))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw.2.2
  refine ⟨positiveScales a, ⟨?_, ?_⟩, ⟨hm, ?_⟩, ?_⟩
  · intro n
    exact Real.toNNReal_pos.mpr (hpos _)
  · simpa only [positiveScales_size, Real.toNNReal_zero, Function.comp_def] using
      (continuous_real_toNNReal.tendsto 0).comp hzero
  · simpa only [positiveScales_size] using ht
  · simpa only [ST4.MeshLimit, positiveScales_size] using
      hmesh _ hm _ ht

theorem L11_15_of (hroot : E11_23) (hzero : U11_7d)
    (hjoint : U11_7e) : L11_15 := by
  intro ξ D hD
  exact ⟨S22.finiteCalibration D, (hroot ξ D hD).1,
    hzero ξ D hD, hjoint ξ D hD⟩

theorem T1_2_from_calibration (h1 : T1_1) (hf : FiniteSetup)
    (hn : MetricNormalization) (hfinite : FiniteLawIdentification)
    (htarget : TargetLawIdentification) (hmesh : MeshProjection)
    (hroot : E11_23) (hzero : U11_7d) (hjoint : U11_7e) : ST4.T1_2 :=
  T1_2_of h1 hf
    (JointUniversality_of h1 hf hfinite htarget hmesh
      (L11_15_of hroot hzero hjoint)) hn

/-- The top chain closes at P11.14. All inputs are closed propositions;
the calibration sequence is the one already defined by S22. -/
theorem T1_2_from_P11_14 (h1 : T1_1) (hf : FiniteSetup)
    (hn : MetricNormalization) (hfinite : FiniteLawIdentification)
    (htarget : TargetLawIdentification) (hmesh : MeshProjection)
    (hu : PerimeterUnits) (hg : E9_13_actual) (hj : P11_14)
    (hi : U11_7g) (hr : E11_23) (hm : U11_7b)
    (hscale : JointRescalingTransfer) (hs : CommonSubsequenceLimit) : ST4.T1_2 :=
  T1_2_from_calibration h1 hf hn hfinite htarget hmesh hr
    (U11_7d_of hu hg hj hi hs) (U11_7e_of hj hi hr hm hscale hs)

/-- Complete top assembly down to the common extraction and local rigidity. -/
theorem T1_2_from_extraction (h1 : T1_1) (hf : FiniteSetup)
    (hn : MetricNormalization) (hfinite : FiniteLawIdentification)
    (htarget : TargetLawIdentification) (hmesh : MeshProjection)
    (hu : PerimeterUnits) (hex : CommonExtractionExists) (hrig : P9_9)
    (hend : P10_10) (hlaw : JointLawTransfer) (hi : U11_7g)
    (hr : E11_23) (hm : U11_7b) (hscale : JointRescalingTransfer)
    (hs : CommonSubsequenceLimit) : ST4.T1_2 :=
  T1_2_from_P11_14 h1 hf hn hfinite htarget hmesh hu hrig.1
    (P11_14_of hex hrig hend hlaw) hi hr hm hscale hs

/-- The single extraction package is sufficient at the top. Its freely mixed
and opposite-marked components remain distinct from its fixed-size component. -/
theorem T1_2_from_package (h1 : T1_1) (hf : FiniteSetup)
    (hn : MetricNormalization) (hfinite : FiniteLawIdentification)
    (htarget : TargetLawIdentification) (hmesh : MeshProjection)
    (hu : PerimeterUnits) (hex : CommonExtractionPackage) (hrig : P9_9)
    (hend : P10_10) (hlaw : JointLawTransfer) (hi : U11_7g)
    (hr : E11_23) (hm : U11_7b) (hscale : JointRescalingTransfer)
    (hs : CommonSubsequenceLimit) : ST4.T1_2 :=
  T1_2_from_extraction h1 hf hn hfinite htarget hmesh hu hex.1 hrig hend
    hlaw hi hr hm hscale hs

end CriticalFK.I01
