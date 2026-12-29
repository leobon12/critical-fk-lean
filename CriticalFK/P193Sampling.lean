import CriticalFK.S09StatementsSampling
import CriticalFK.P49ThreeMarks
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Third-product area sampling (page 85). All pushforwards below use the
specified Borel spaces and continuous, hence measurable, maps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P193

/-- The integral formulation in Section 9 is exactly the weak topology on
probability measures; this also applies to the product space of three marks. -/
theorem finiteWeakly_iff_tendsto {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E) :
    S09.FiniteWeakly (fun n => (μ n : Measure E)) (ν : Measure E) ↔
      Tendsto μ atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f
    exact h.2.2 f f.continuous f.isBounded_range
  · intro h
    refine ⟨fun _ => inferInstance, inferInstance, ?_⟩
    intro f hf hb
    exact h (⟨⟨f, hf⟩, Metric.isBounded_range_iff.mp hb⟩ : BoundedContinuousFunction E ℝ)

theorem continuous_triple :
    Continuous (fun p : ST3.Sphere × ST3.Sphere × ST3.Sphere =>
      ![p.1, p.2.1, p.2.2]) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

/-- The actual ST2 kernel, viewed as a probability measure. -/
def tripleLaw (μ : ProbabilityMeasure ST3.Sphere) :
    ProbabilityMeasure (Fin 3 → ST3.Sphere) :=
  (μ.prod (μ.prod μ)).map (fun p => ![p.1, p.2.1, p.2.2])

theorem tripleLaw_coe (μ : ProbabilityMeasure ST3.Sphere) :
    (tripleLaw μ : Measure (Fin 3 → ST3.Sphere)) =
      ST2.threeAreaMarks (μ : Measure ST3.Sphere) := rfl

/-- Continuity holds globally, including atomic input laws. Diffuseness is
needed only for the distinctness conclusion, not for sampling continuity. -/
theorem continuous_tripleLaw : Continuous tripleLaw := by
  apply ProbabilityMeasure.continuous_map continuous_triple |>.comp
  exact ProbabilityMeasure.continuous_prod.comp
    (continuous_id.prodMk
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)))

theorem AreaTripleSampling_of : CriticalFK.S09.AreaTripleSampling := by
  intro μ ν hμ hν hw hd
  let := hμ
  let := hν
  let m : ℕ → ProbabilityMeasure ST3.Sphere := fun n => ⟨μ n, hμ n⟩
  let v : ProbabilityMeasure ST3.Sphere := ⟨ν, hν⟩
  have hm : Tendsto m atTop (𝓝 v) := (finiteWeakly_iff_tendsto m v).mp hw
  have ht := continuous_tripleLaw.continuousAt.tendsto.comp hm
  exact ⟨(finiteWeakly_iff_tendsto (fun n => tripleLaw (m n)) (tripleLaw v)).mpr ht,
    P49.threeAreaMarks_distinct ν hd⟩

end CriticalFK.P193
