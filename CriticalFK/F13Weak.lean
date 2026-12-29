import CriticalFK.F13Definitions
import ParameterizedWalk.Path.PathSpaceLaws

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- Weak convergence can be tested by the actual Prokhorov distance. -/
theorem weak_iff_prokhorov {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SeparableSpace S] (μn : ℕ → ProbabilityMeasure S)
    (μ : ProbabilityMeasure S) :
    Tendsto μn atTop (𝓝 μ) ↔
      Tendsto (fun n => levyProkhorovEDist (μn n : Measure S) (μ : Measure S))
        atTop (𝓝 0) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)
  constructor
  · intro h
    exact tendsto_iff_edist_tendsto_0.mp (e.continuous.continuousAt.tendsto.comp h)
  · intro h
    have he : Tendsto (fun n => e (μn n)) atTop (𝓝 (e μ)) :=
      tendsto_iff_edist_tendsto_0.mpr h
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he

theorem projection_weak {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SeparableSpace S]
    (μn : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S)
    (f : ℕ → S → S) (hf : ∀ n, Measurable (f n))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hmesh : ∀ n z, dist (f n z) z ≤ r n)
    (hμ : Tendsto μn atTop (𝓝 μ)) :
    Tendsto (fun n => (μn n).map (f n)) atTop (𝓝 μ) := by
  have hbound (n : ℕ) :
      levyProkhorovEDist ((μn n).map (f n) : Measure S) (μn n : Measure S) ≤
        ENNReal.ofReal (r n) := by
    have hbad : (μn n : Measure S) {z | ENNReal.ofReal (r n) < edist (f n z) z} = 0 := by
      have hempty : {z | ENNReal.ofReal (r n) < edist (f n z) z} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        change ENNReal.ofReal (r n) < edist (f n z) z at hz
        rw [edist_dist] at hz
        exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (hmesh n z))) hz
      rw [hempty, measure_empty]
    have h := ParameterizedWalk.levyProkhorovEDist_map_le_of_coupling
      (P := (μn n : Measure S)) (hf n).aemeasurable measurable_id.aemeasurable
      (η := ENNReal.ofReal (r n)) (hbad.le.trans (by positivity))
    simpa only [Measure.map_id, ProbabilityMeasure.toMeasure_map] using h
  apply (weak_iff_prokhorov _ _).mpr
  have hr' : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  have ht := hr'.add ((weak_iff_prokhorov _ _).mp hμ)
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le)
  intro n
  exact (levyProkhorovEDist_triangle _ (μn n : Measure S) _).trans
    (add_le_add (hbound n) le_rfl)

end CriticalFK.F13
