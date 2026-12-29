import CriticalFK.P05CircleBlock
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric DFGPS

namespace CriticalFK.P05

lemma aemeasurable_continuous_map {X Ω : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [Nonempty X]
    [PolishSpace C(X, ℝ)] [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → C(X, ℝ)} (h : ∀ x, AEMeasurable (fun ω => F ω x) P) :
    AEMeasurable F P := by
  let E : C(X, ℝ) → ℕ → ℝ := fun f n => f (denseSeq X n)
  have hE : Measurable E := measurable_pi_iff.2 fun n => ContinuousMap.measurable_eval _
  have hi : Function.Injective E := by
    intro f g hfg
    apply ContinuousMap.ext
    exact congrFun (Continuous.ext_on (denseRange_denseSeq X) f.continuous g.continuous
      (by rintro _ ⟨n, rfl⟩; exact congrFun hfg n))
  have he : MeasurableEmbedding E := hE.measurableEmbedding hi
  obtain ⟨g, hg, hgF⟩ : AEMeasurable (fun ω => E (F ω)) P :=
    aemeasurable_pi_iff.2 fun n => h _
  refine ⟨fun ω => he.invFun (g ω), he.measurable_invFun.comp hg, ?_⟩
  filter_upwards [hgF] with ω hω
  rw [← hω]
  exact (he.leftInverse_invFun _).symm

/-- The continuous version may be selected measurably, with every sample
continuous. Logarithmic radius makes the parameter space locally compact. -/
theorem exists_measurable_circle_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistC} (hh : IsWholePlaneGFF h P) :
    ∃ H : ℝ → ℂ → Ω → ℝ, IsCircleAvgVersion h P H ∧
      (∀ r, 0 < r → ∀ z, Measurable (H r z)) := by
  obtain ⟨H, hc, he⟩ := CircleAvg.exists_continuous_version_circleAvg hh
  let F : Ω → C(ℝ × ℂ, ℝ) := fun ω =>
    ⟨fun p => H (Real.exp p.1) p.2 ω,
      (hc ω).comp_continuous
        (show Continuous (fun p : ℝ × ℂ => (Real.exp p.1, p.2)) by fun_prop)
        (fun p => ⟨Real.exp_pos _, mem_univ _⟩)⟩
  have hF : AEMeasurable F P := aemeasurable_continuous_map fun p =>
    (CircleAvg.measurable_cInc hh _ _ _ _).aemeasurable.congr (he _ (Real.exp_pos _) _).symm
  let G := hF.mk F
  have hG : Measurable G := hF.measurable_mk
  let J : ℝ → ℂ → Ω → ℝ := fun r z ω => G ω (Real.log r, z) + circleAvg (h ω) 1 0
  refine ⟨J, ⟨fun ω => ?_, fun r hr z => ?_⟩, fun r hr z => ?_⟩
  · have hlog : ContinuousOn (fun p : ℝ × ℂ => (Real.log p.1, p.2)) (Ioi 0 ×ˢ univ) :=
      ((Real.continuousOn_log.comp continuous_fst.continuousOn
        (fun p hp => ne_of_gt hp.1)).prodMk continuous_snd.continuousOn)
    exact ((G ω).continuous.comp_continuousOn hlog).add continuousOn_const
  · filter_upwards [hF.ae_eq_mk, he r hr z] with ω hω heω
    change G ω (Real.log r, z) + circleAvg (h ω) 1 0 = _
    change F ω = G ω at hω
    rw [← hω]
    change H (Real.exp (Real.log r)) z ω + circleAvg (h ω) 1 0 = _
    rw [Real.exp_log hr, heω]
    ring
  · exact ((ContinuousMap.measurable_eval _).comp hG).add
      ((measurable_circleAvg_left 1 0).comp hh.measurable)

end CriticalFK.P05
