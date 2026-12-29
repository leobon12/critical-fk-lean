import CriticalFK.P1604Window
import CriticalFK.P705Plan
import CriticalFK.P565Fields

/-! P1451: the law of the two fields of an ordinary extraction has the null sets of the critical sphere with an independent
Gaussian height and an independent auxiliary field. Below: `P705.plain_ac_painted` (both colourings occur); above:
`P705.painted_ac` (a coloured field is the plain one or its shift by half a period). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1451
open I01

/-- Marked sphere and height without the marked loop. -/
def forget (q : S09.SphereMarked × ℝ) : S09.SphereSample × ℝ := (q.1.1,q.2)

theorem measurable_forget : Measurable forget := (measurable_fst.comp measurable_fst).prodMk measurable_snd

theorem class_forget {M : Measure (S09.SphereMarked × ℝ)} (hM : M ≪ ordinaryContinuumClass) :
    M.map forget ≪ S09.sphereSamplingLaw.prod (gaussianReal 0 1) := by
  have := P192.marked_sfinite
  have := P193.sphereSamplingLaw_probability
  have e : ordinaryContinuumClass.map forget =
      ((S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}).map Prod.fst).prod (gaussianReal 0 1) := by
    have h := Measure.map_prod_map (S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}) (gaussianReal 0 1)
      (measurable_fst (α := S09.SphereSample)) measurable_id
    rw [Measure.map_id] at h
    exact h.symm
  refine (hM.map measurable_forget).trans ?_
  rw [e]
  exact (((Measure.absolutelyContinuous_restrict (s := {z | OrdinaryEnds z})).map measurable_fst).trans
    P565.marked_fst_ac).prod Measure.AbsolutelyContinuous.rfl

/-- The plain kernel over marked sphere and height. -/
def plainKernel : Kernel (S09.SphereMarked × ℝ) S10.WallSample := P705.sampleKernel.comap forget measurable_forget

instance [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel plainKernel := by unfold plainKernel; infer_instance

/-- The colouring, and the real field. -/
def colour (s : (S09.SphereMarked × ℝ) × S10.WallSample) : S10.WallSample :=
  paintSample (gaugeMap .marks s.1.1.1) s.1.1 s.2

def height (q : S09.SphereMarked × ℝ) : PlaneField := shift (ST2.localField 2 (gaugeTarget .marks q.1.1).1.1) q.2

theorem measurable_colour : Measurable colour :=
  (P589.Colours.paintSample_measurable .marks).comp
    (f := fun s : (S09.SphereMarked × ℝ) × S10.WallSample => (s.1.1,s.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem measurable_height : Measurable height := by
  have h1 : Measurable fun q : S09.SphereMarked × ℝ => (gaugeTarget .marks q.1.1).1.1 :=
    continuous_fst.measurable.comp ((P589.gaugeTarget_measurable .marks).comp (measurable_fst.comp measurable_fst)).fst
  exact Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp h1).prodMk measurable_snd)

theorem measurable_plain : Measurable fun s : (S09.SphereMarked × ℝ) × S10.WallSample => (height s.1,s.2.1) :=
  (measurable_height.comp measurable_fst).prodMk measurable_snd.fst

theorem painted_eq [IsMarkovKernel fieldCompanionKernel] (M : Measure (S09.SphereMarked × ℝ)) [SFinite M] :
    M ⊗ₘ (P705.paintedKernel .marks).comap Prod.fst measurable_fst =
      (M ⊗ₘ plainKernel).map fun s => (s.1,colour s) :=
  (P705.compProd_map_pair M plainKernel _ (f := fun q w => colour (q,w)) measurable_colour fun q => by
    rw [Kernel.comap_apply, P705.paintedKernel_apply, plainKernel, Kernel.comap_apply, P705.sampleKernel,
      Kernel.comap_apply]
    rfl).symm

theorem plain_reference (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) [IsMarkovKernel fieldCompanionKernel]
    {M : Measure (S09.SphereMarked × ℝ)} [SFinite M] (hM : M ≪ ordinaryContinuumClass) :
    (M ⊗ₘ plainKernel).map (fun s => (height s.1,s.2.1)) ≪ (P701.realLaw .free).prod S10.auxiliaryLaw := by
  have := P193.sphereSamplingLaw_probability
  have a1 : (M ⊗ₘ plainKernel).map (Prod.map forget id) = M.map forget ⊗ₘ P705.sampleKernel :=
    P705.push_compProd measurable_forget
  have a2 : (M ⊗ₘ plainKernel).map (fun s => (height s.1,s.2.1)) =
      (M.map forget ⊗ₘ P705.sampleKernel).map P705.plainRead := by
    rw [← a1, Measure.map_map P705.plainRead_measurable (measurable_forget.prodMap measurable_id)]
    rfl
  rw [a2, ← P701.reference_sample h hU .free]
  exact ((class_forget hM).compProd_left _).map P705.plainRead_measurable

/-- Above: the coloured fields have no other null sets than the independent pair. -/
theorem painted_reference (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) {M : Measure (S09.SphereMarked × ℝ)} [SFinite M]
    (hM : M ≪ ordinaryContinuumClass) :
    P705.paintedFields M ≪ (P701.realLaw .free).prod S10.auxiliaryLaw := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of h hU).1
  have : SFinite (P701.realLaw .free) := by unfold P701.realLaw P701.unitRealLaw; infer_instance
  have h1 := P705.painted_ac (μ := M ⊗ₘ plainKernel) (f := colour) (h := height) (fun s => P705.paintSample_cases _ _ _)
    measurable_plain.aemeasurable ((measurable_height.comp measurable_fst).prodMk measurable_colour.fst).aemeasurable
    (plain_reference h hU hM)
  have e : P705.paintedFields M = (M ⊗ₘ plainKernel).map (fun s => (height s.1,(colour s).1)) := by
    rw [P705.paintedFields, painted_eq, Measure.map_map P705.paintedRead_measurable (measurable_fst.prodMk measurable_colour)]
    rfl
  rw [e]
  exact h1

/-- **The fields of an ordinary extraction.** -/
theorem ordinary_class (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    P701.Equiv' ((ordinaryFieldLaw x).map (ordinaryFields x)) (P1604.real.prod S10.auxiliaryLaw) := by
  have hf := P513.FieldCompanionExtension_of h hU
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure x.law := hx.2.1
  have hj : Measurable fun ω => (x.limit ω,x.height ω) := hx.2.2.2.1.prodMk hx.2.2.2.2.1
  have e : (ordinaryFieldLaw x).map (ordinaryFields x) = P705.paintedFields (x.law.map fun ω => (x.limit ω,x.height ω)) := by
    rw [P705.ordinaryFieldLaw_painted x hx.2.2.2.1, P705.paintedFields,
      ← P705.push_compProd (κ := (P705.paintedKernel .marks).comap Prod.fst measurable_fst) hj,
      Measure.map_map P705.paintedRead_measurable (hj.prodMap measurable_id)]
    congr 1
  rw [e, ← P1604.real_eq, ← P701.realLaw_free]
  refine ⟨painted_reference h hU hx.2.2.2.2.2.1, ?_⟩
  have h1 := P705.plain_ac_painted hB (ρ := P701.heightLaw .free) hx.2.2.2.2.2.2.1
  rwa [P701.reference_sample h hU] at h1

end CriticalFK.P1451
#print axioms CriticalFK.P1451.ordinary_class
