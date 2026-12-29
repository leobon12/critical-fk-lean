import CriticalFK.F13Common

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- An onto approximate isometry with the pushed measure controls GHP for
arbitrary mass. -/
theorem ghpEDist_le_of_surjective_map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) (hs : Function.Surjective f)
    {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ x y, |dist x y - dist (f x) (f y)| ≤ 2 * ε) :
    ghpEDist μ (μ.map f) ≤ ENNReal.ofReal ε := by
  let m := glueMetricApprox id f ε hε hd
  letI : MetricSpace (X ⊕ Y) := m
  letI : TopologicalSpace (X ⊕ Y) := m.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have hl : Isometry (Sum.inl : X → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  have hr : Isometry (Sum.inr : Y → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  let a : Ambient X Y := ⟨m, hl, hr⟩
  have hp (x : X) : dist (Sum.inl x) (Sum.inr (f x)) = ε := glueDist_glued_points id f ε x
  apply iInf_le_of_le a
  apply max_le
  · apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.inr (f x), mem_range_self _, by rw [edist_dist, hp]⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨Sum.inl x, mem_range_self _, by rw [edist_comm, edist_dist, hp]⟩
  · change levyProkhorovEDist (μ.map Sum.inl) ((μ.map f).map Sum.inr) ≤ _
    rw [Measure.map_map hr.continuous.measurable hf]
    exact prokhorov_map_dist_le μ hl.continuous.measurable (hr.continuous.measurable.comp hf)
      (fun x => (hp x).le)

/-- Uniform additive bounds on all set masses bound Prokhorov distance. -/
theorem prokhorov_le_of_set_bound {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) {δ : ℝ≥0∞}
    (h : ∀ s, MeasurableSet s → μ s ≤ ν s + δ ∧ ν s ≤ μ s + δ) :
    levyProkhorovEDist μ ν ≤ δ := by
  apply levyProkhorovEDist_le_of_forall
  intro ε s hδε hε hs
  have he : 0 < ε.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hδε).ne' hε.ne
  have hh : s ⊆ thickening ε.toReal s := self_subset_thickening he s
  exact ⟨(h s hs).1.trans (add_le_add (measure_mono hh) hδε.le),
    (h s hs).2.trans (add_le_add (measure_mono hh) hδε.le)⟩

end CriticalFK.F13
