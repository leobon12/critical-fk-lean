import CriticalFK.P513Action
import CriticalFK.P266Remark
import CriticalFK.P191Probability
import CriticalFK.P203WallMeasurable
import CriticalFK.I01StatementsFieldKernels
import CriticalFK.I01DefsOrdinaryBorel
import CriticalFK.S10StatementsReconstruction

/-! P513: the marginal of the normalized sphere with its loops, and the fixed conditional law
of the imaginary field (with its walls) given sphere and loops. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical ProbabilityTheory
namespace CriticalFK.P513

theorem resampling : ST2.ResamplingInvariant ST2.Pcrit := by
  rw [P266.pcrit_eq]
  exact P266.theorem_1_1.1.1.1.resampling

/-- Marks are sampled from the state only, so the loops stay independent of state and marks. -/
theorem sampling_eq :
    S09.sphereSamplingLaw =
      ((ST2.stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
        (fun q => ((q.1.1, q.2), q.1.2)) := by
  have hk : Measurable (fun s : ST2.State =>
      (ST2.threeAreaMarks (s.2 : Measure ST2.Sphere)).map (fun p => (s, p))) :=
    resampling.kernel_measurable
  have := resampling.joint_probability
  have hm : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ((q.1.1, q.2), q.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hs := P189.sampling_measurable
  ext A hA
  have hmA : Measurable (fun a : ST2.State × ST3.LoopCollection =>
      ((ST2.threeAreaMarks (a.1.2 : Measure ST2.Sphere)).map (fun p => (a, p))) A) :=
    (Measure.measurable_coe hA).comp hs
  rw [Measure.map_apply hm hA, S09.sphereSamplingLaw, Measure.bind_apply hA hs.aemeasurable,
    Measure.prod_apply_symm (hm hA), lintegral_prod_symm _ hmA.aemeasurable]
  refine lintegral_congr fun Γ => ?_
  have hA' : MeasurableSet ((fun q : ST2.State × (Fin 3 → ST2.Sphere) => (q, Γ)) ⁻¹'
      ((fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
        ((q.1.1, q.2), q.1.2)) ⁻¹' A)) := measurable_prodMk_right (hm hA)
  rw [ST2.stateAndMarks, Measure.bind_apply hA' hk.aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [Measure.map_apply measurable_prodMk_left hA', Measure.map_apply measurable_prodMk_left hA]
  rfl

theorem normalized_law (h : S02.CLE4SphereLaw) :
    S09.sphereSamplingLaw.map normalized =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection) := by
  have := resampling.joint_probability
  have hm : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ((q.1.1, q.2), q.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hl : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      (q.1, ST3.mapCollection (S16.prescribedNormalization q.1.2) q.2)) :=
    measurable_fst.prodMk (measurable_normalizedLoops.comp (measurable_fst.snd.prodMk measurable_snd))
  have ht := P352.decoration_transfer h _ (ST2.stateAndMarks ST2.Pcrit)
    (fun q => S16.prescribedNormalization q.2) (fun q => prescribed_mobius q.2) hl
  have hr : Measurable (fun q : ST2.State × (Fin 3 → ST2.Sphere) => ST2.resampledState q.1 q.2) :=
    P46.measurable_resampledState
  have hst : (ST2.stateAndMarks ST2.Pcrit).map (fun q => ST2.resampledState q.1 q.2) =
      (ST2.Pcrit : Measure ST2.State) := resampling.stationary
  rw [sampling_eq, Measure.map_map measurable_normalized hm]
  calc _ = (((ST2.stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
        (fun q => (q.1, ST3.mapCollection (S16.prescribedNormalization q.1.2) q.2))).map
          (Prod.map (fun q => ST2.resampledState q.1 q.2) id) := by
        rw [Measure.map_map (hr.prodMap measurable_id) hl]
        rfl
    _ = _ := by
        rw [ht, ← Measure.map_prod_map _ _ hr measurable_id, hst, Measure.map_id]

/-- Goal 2. -/
theorem NormalizedSphereLaw_of (h : S02.CLE4SphereLaw) : I01.NormalizedSphereLaw := by
  intro Ω _ x hx
  have hl : Measurable x.limit := hx.2.2.2.1
  refine ⟨measurable_normalized.comp hl, ?_⟩
  change x.law.map (normalized ∘ x.limit) = _
  rw [← Measure.map_map measurable_normalized hl, hx.2.2.2.2.1, normalized_law h]

/-- Goal 1. Only the law of the unmarked loops of the preliminary coupling is used. -/
theorem FieldCompanionExtension_of (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) :
    I01.FieldCompanionExtension := by
  obtain ⟨hP, -, -, -, ⟨ν, hν, hlaw⟩, -⟩ := (hU false).1
  rw [h.2.1 ν hν] at hlaw
  have := hP
  have hu : Measurable (fun w : S10.WallSample => S10.unmarked w.2) :=
    P203.measurable_unmarked.comp measurable_snd
  have : Nonempty S10.WallSample := ⟨(reduceField S10.commonPeriod 0, fun _ => none)⟩
  let X : ST2.State × S10.WallSample → ST2.State × ST3.LoopCollection :=
    fun z => (z.1, S10.unmarked z.2.2)
  have hX : Measurable X := measurable_fst.prodMk (hu.comp measurable_snd)
  have : IsProbabilityMeasure I01.sphereFieldLaw := by unfold I01.sphereFieldLaw; infer_instance
  have hfst : I01.sphereFieldLaw.map X =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection) := by
    change ((ST2.Pcrit : Measure ST2.State).prod (S10.preliminaryLaw false)).map
      (Prod.map id (fun w : S10.WallSample => S10.unmarked w.2)) = _
    rw [← Measure.map_prod_map _ _ measurable_id hu, Measure.map_id, hlaw]
  have hex : ∃ K, I01.FieldCompanionKernelSpec K :=
    ⟨condDistrib Prod.snd X I01.sphereFieldLaw, inferInstance, by
      rw [← hfst]
      exact compProd_map_condDistrib hX.aemeasurable measurable_snd.aemeasurable⟩
  unfold I01.FieldCompanionExtension I01.fieldCompanionKernel
  rw [dite_eq_left hex]
  exact hex.choose_spec

end CriticalFK.P513

#print axioms CriticalFK.P513.NormalizedSphereLaw_of
#print axioms CriticalFK.P513.FieldCompanionExtension_of
