import CriticalFK.P705Defs
import CriticalFK.P705Transfer
import CriticalFK.P250Sphere
import CriticalFK.P357Read
import CriticalFK.P701Fields

/-! P705: the state with its marks at 0, 1, ∞ is a Borel function of its area (`StateFromArea`), from P2.9 and the global
reader of Lemma 8.6 (`P357.global_reader`, proved). The window is the plane without the marks 0 and 1. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

theorem pt_embedding : MeasurableEmbedding (pt : ℂ → ST2.Sphere) := OnePoint.isOpenEmbedding_coe.measurableEmbedding

/-- A measure of the sphere in the plane; zero if its mass is above one. -/
def planePart (ν : Measure ST2.Sphere) : Measure ℂ := if ν univ ≤ 1 then ν.comap pt else 0

theorem planePart_measurable : Measurable planePart := by
  refine Measurable.ite (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [pt_embedding.comap_apply]
  exact Measure.measurable_coe (pt_embedding.measurableSet_image.2 hs)

theorem probability_coe : Measurable fun ν : ST2.SphereProbability => (ν : Measure ST2.Sphere) := by
  let : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric
  exact P49.measurable_probability_coe

theorem fst_measurable : Measurable (Prod.fst : ST2.State → ST2.HMinusOne) := continuous_fst.measurable

theorem pair_measurable {f : ST2.SphereProbability → ST2.HMinusOne} (hf : Measurable f) :
    Measurable fun ν => ((f ν,ν) : ST2.State) := by
  have : PolishSpace ST2.HMinusOne := P11.hMinusOne_polish
  let : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace ST2.SphereProbability := by infer_instance
  have e : (Prod.instMeasurableSpace : MeasurableSpace (ST2.HMinusOne × ST2.SphereProbability)) = borel _ :=
    BorelSpace.measurable_eq
  have h : Measurable[_, Prod.instMeasurableSpace] fun ν : ST2.SphereProbability => (f ν,ν) := hf.prodMk measurable_id
  rw [e] at h
  exact h

instance planePart_finite (ν : Measure ST2.Sphere) : IsFiniteMeasure (planePart ν) := by
  unfold planePart
  split_ifs with h
  · refine ⟨?_⟩
    rw [pt_embedding.comap_apply]
    exact ((measure_mono (subset_univ _)).trans h).trans_lt ENNReal.one_lt_top
  · infer_instance

theorem global_input (hP : S01.P2_9) :
    S16.GlobalReaderInput (S01.fieldMarginal ST2.Pcrit) (fun H => planePart (ST2.criticalArea H)) := by
  have hF : Measurable fun H : ST2.HMinusOne => restrictField S01.sampledPlaneWindow (ST2.localField 2 H) :=
    (Lib.N2_3R.measurable_restrictField le_top).comp (P11.measurable_localField 2)
  have hA : Measurable fun H => planePart (ST2.criticalArea H) := planePart_measurable.comp hP.2.1.measurable_area
  have hpts := P54.sampledWindow_points
  refine ⟨hA, fun _ => S01.sampledPlaneWindow, fun _ => univ, fun _ => ⟨MeasurableSet.univ, hF, ?_, ?_⟩, ?_⟩
  · rw [Measure.restrict_univ, S01.fieldMarginal, Measure.map_map hF fst_measurable]
    exact hP.1
  · rw [Measure.restrict_univ, S01.fieldMarginal]
    have hU := S01.sampledPlaneWindow.isOpen.measurableSet
    refine (ae_map_iff fst_measurable.aemeasurable (measurableSet_kernel_eq
      (κ := fun H => (planePart (ST2.criticalArea H)).restrict (points S01.sampledPlaneWindow))
      (η := fun H => S01.criticalChaos (restrictField S01.sampledPlaneWindow (ST2.localField 2 H))) ?_ ?_)).2 ?_
    · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      simp only [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter hU)).comp hA
    · exact (P53.measurable_criticalChaos _).comp hF
    · have hsub : pt '' (S01.sampledPlaneWindow : Set ℂ) ⊆ ST2.punctured := by
        rintro _ ⟨z, hz, rfl⟩
        exact (P03.pt_mem_punctured_iff_regular z).mpr hz
      filter_upwards [P250.sphere_area_bridge P46.compact_chart_local_limits hP S01.sampledPlaneWindow le_rfl hsub,
        hP.2.1.mass_one] with s h1 h2
      have h3 : planePart (ST2.criticalArea s.1) = (ST2.criticalArea s.1).comap pt := ite_eq_left h2.le
      rw [h3, ← pt_embedding.comap_map (S01.criticalChaos _), h1]
      exact pt_embedding.restrict_comap _ _
  · refine ae_of_all _ fun H => (Set.toFinite ({0, 1} : Set ℂ)).subset fun z hz => ?_
    by_contra h
    refine hz.2 (mem_iUnion.2 ⟨0, ?_⟩)
    simp only [mem_univ, ite_true]
    rw [hpts]
    exact h

theorem state_reader (hP : S01.P2_9) : ∃ ρ : ST2.SphereProbability → ST2.State, Measurable ρ ∧
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ρ s.2 = s := by
  have : IsProbabilityMeasure (S01.fieldMarginal ST2.Pcrit) :=
    (Measure.isProbabilityMeasure_map_iff fst_measurable.aemeasurable).2 inferInstance
  obtain ⟨-, r, hr, h⟩ := P357.global_reader _ _ (global_input hP)
  refine ⟨fun ν => (r (planePart ν),ν), pair_measurable
    (hr.comp (planePart_measurable.comp probability_coe)), ?_⟩
  filter_upwards [ae_of_ae_map fst_measurable.aemeasurable h, hP.2.1.equals_nu] with s h1 h2
  refine Prod.ext ?_ rfl
  change r (planePart (s.2 : Measure ST2.Sphere)) = s.1
  rw [← h2]
  exact h1

theorem StateFromArea_of (hP : S01.P2_9) (hC : S02.CLE4SphereLaw) : StateFromArea := by
  obtain ⟨ρ, hρ, h⟩ := state_reader hP
  refine ⟨ρ, hρ, ?_⟩
  have hm : Measurable (gaugeTarget .marks) := P589.gaugeTarget_measurable _
  have h1 : ∀ᵐ q ∂S09.sphereSamplingLaw.map (gaugeTarget .marks), ρ q.1.2 = q.1 := by
    rw [P701.normalized_eq, P513.normalized_law hC]
    exact Measure.quasiMeasurePreserving_fst.ae h
  exact ae_of_ae_map hm.aemeasurable h1

end CriticalFK.P705

#print axioms CriticalFK.P705.StateFromArea_of
