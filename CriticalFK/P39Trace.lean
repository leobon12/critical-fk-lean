import CriticalFK.P39Definitions
import CriticalFK.ST1Geometry

noncomputable section
open Set Topology MeasureTheory Metric
namespace CriticalFK.P39
open ST3

theorem loop_standardBorel : StandardBorelSpace Loop := by
  have := loop_polish
  infer_instance

theorem nonconstant_standardBorel : StandardBorelSpace NonconstantLoop :=
  by
    have := loop_polish
    have hd : Continuous Loop.diameter :=
      (LipschitzWith.of_dist_le_mul (K := 2) fun a b => diameter_lipschitz a b).continuous
    exact (measurableSet_lt measurable_const hd.measurable).standardBorel

theorem collection_standardBorel : StandardBorelSpace LoopCollection := by
  have := collection_polish
  infer_instance

theorem trace_lipschitz : LipschitzWith 1 traceCompact := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  change hausdorffDist a.trace b.trace ≤ rawLoopDist (Quot.out a) (Quot.out b)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨h, rfl⟩
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨t, rfl⟩
    exact ⟨Quot.out b (h t), ⟨h t, rfl⟩,
      ContinuousMap.dist_apply_le_dist (f := Quot.out a)
        (g := (Quot.out b).comp ⟨h, h.continuous⟩) t⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨Quot.out a (h.symm t), ⟨h.symm t, rfl⟩, ?_⟩
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Homeomorph.apply_symm_apply, dist_comm] using
      (ContinuousMap.dist_apply_le_dist (f := Quot.out a)
        (g := (Quot.out b).comp ⟨h, h.continuous⟩) (h.symm t))

theorem trace_measurable : Measurable traceCompact := trace_lipschitz.continuous.measurable

theorem diameter_measurable : Measurable Loop.diameter :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun a b => diameter_lipschitz a b).continuous.measurable

theorem trace_membership_measurable :
    @MeasurableSet (Loop × Sphere)
      (@Prod.instMeasurableSpace Loop Sphere ST3.loopMeasurable ST1.sphereMeasurable)
      {p : Loop × Sphere | p.2 ∈ p.1.trace} := by
  have hc : Continuous fun p : Loop × Sphere => infDist p.2 p.1.trace :=
    TopologicalSpace.NonemptyCompacts.lipschitz_infDist.continuous.comp
      (continuous_snd.prodMk (trace_lipschitz.continuous.comp continuous_fst))
  have he : {p : Loop × Sphere | p.2 ∈ p.1.trace} =
      {p | infDist p.2 p.1.trace = 0} := by
    ext p
    exact (traceCompact p.1).isCompact.isClosed.mem_iff_infDist_zero
      (traceCompact p.1).nonempty
  rw [he]
  exact isClosed_eq hc continuous_const |>.measurableSet

theorem complement_measurable : Measurable complementWindow := by
  have : PolishSpace Loop := loop_polish
  apply MoT.S05M2.measurable_window_iff.mpr
  intro q r hr
  apply (loopOf_continuous.measurable.measurableSet_preimage_iff_of_surjective
    (show Function.Surjective loopOf from Quot.mk_surjective)).mp
  let K : Set Sphere := OnePoint.some '' closedBall (MoT.S05M2.rpt q) (r : ℝ)
  have hK : IsCompact K := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have he : loopOf ⁻¹' {a | closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆
      IGBlueprint.points (complementWindow a)} =
      {η : ParametrizedLoop | MapsTo η univ Kᶜ} := by
    ext η
    simp only [mem_preimage, mem_ofPred_eq, complementWindow, IGBlueprint.points,
      planeTrace, trace_loopOf]
    constructor
    · intro h t _ ⟨z, hz, he⟩
      exact h hz ⟨t, he.symm⟩
    · intro h z hz ⟨t, ht⟩
      exact h (mem_univ t) ⟨z, hz, ht.symm⟩
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hK.isClosed.isOpen_compl).measurableSet

end CriticalFK.P39
