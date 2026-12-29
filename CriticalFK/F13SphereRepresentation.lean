import CriticalFK.F13SphereCodes

/-! Canonical compact measured realizations of continuous sphere metrics. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.F13

/-- A continuous metric code, carrying any Borel probability area. -/
def sphereCodeSpace (ν : ST3.AreaMeasure) (d : ST2.SphereDistance)
    (hd : SphereMetricCode d) : CompactMM.{0} where
  Carrier := ST3.Sphere
  metric := sphereCompatibleMetric d hd
  compact := inferInstance
  nonempty := inferInstance
  measure := ν
  finite := inferInstance

theorem sphereCodeSpace_represents (ν : ST3.AreaMeasure) (d : ST2.SphereDistance)
    (hd : SphereMetricCode d) : ST4.RepresentsSphere ν d (sphereCodeSpace ν d hd) := by
  refine ⟨Homeomorph.refl _, fun _ _ => rfl, ?_⟩
  exact Measure.map_id.symm

theorem representsSphere_metricCode {ν : ST3.AreaMeasure} {d : ST2.SphereDistance}
    {X : CompactMM.{0}} (h : ST4.RepresentsSphere ν d X) : SphereMetricCode d := by
  obtain ⟨e, he, _⟩ := h
  refine ⟨fun x => (he x x).symm.trans (dist_self _), ?_, ?_, ?_⟩
  · intro x y
    rw [← he, ← he, dist_comm]
  · intro x y z
    rw [← he, ← he, ← he]
    exact dist_triangle _ _ _
  · intro x y hxy
    rw [← he]
    exact dist_pos.2 (fun h => hxy (e.injective h))

theorem representsSphere_exists_iff (ν : ST3.AreaMeasure) (d : ST2.SphereDistance) :
    (∃ X, ST4.RepresentsSphere ν d X) ↔ SphereMetricCode d :=
  ⟨fun ⟨_, h⟩ => representsSphere_metricCode h,
    fun h => ⟨sphereCodeSpace ν d h, sphereCodeSpace_represents ν d h⟩⟩

theorem sphereMM_represents (ν : ST3.AreaMeasure) (d : ST2.SphereDistance)
    (hd : SphereMetricCode d) : ST4.RepresentsSphere ν d (ST4.sphereMM ν d) := by
  have h := (representsSphere_exists_iff ν d).2 hd
  simpa only [ST4.sphereMM, dif_pos h] using h.choose_spec

theorem sphereMetricCode_of_completion {d : ST2.SphereDistance}
    (hd : ST2.CompletionAddsMarks d) : SphereMetricCode d := by
  obtain ⟨m, _, hm, _⟩ := hd
  letI := m
  refine ⟨fun x => (hm x x).symm.trans (dist_self _), ?_, ?_, ?_⟩
  · intro x y
    rw [← hm, ← hm, dist_comm]
  · intro x y z
    rw [← hm, ← hm, ← hm]
    exact dist_triangle _ _ _
  · intro x y hxy
    rw [← hm]
    exact dist_pos.2 hxy

theorem representsSphere_probability {ν : ST3.AreaMeasure} {d : ST2.SphereDistance}
    {X : CompactMM.{0}} (h : ST4.RepresentsSphere ν d X) :
    IsProbabilityMeasure X.measure := by
  obtain ⟨e, _, hμ⟩ := h
  rw [hμ]
  infer_instance

theorem representsSphere_embedded {ν : ST3.AreaMeasure} {d : ST2.SphereDistance}
    {X : CompactMM.{0}} (h : ST4.RepresentsSphere ν d X) :
    RepresentsEmbedded ν (ST4.fullGraph d) X := by
  have hp := representsSphere_probability h
  obtain ⟨e, he, hμ⟩ := h
  refine ⟨hp, e.symm, e.symm.continuous, e.symm.injective, ?_, ?_⟩
  · rw [hμ, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simpa using (Measure.map_id (μ := (ν : Measure ST3.Sphere)))
  · ext p
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      refine ⟨⟨e.symm x, e.symm y, Real.toNNReal (dist x y)⟩, ?_, ?_⟩
      · change (⟨e.symm x, e.symm y, Real.toNNReal (dist x y)⟩ : ST3.GraphPoint) ∈
          (ST4.fullGraph d : Set ST3.GraphPoint)
        rw [ST4.fullGraph_spec_of P60.FullGraphExists_of]
        change Real.toNNReal (dist x y) = Real.toNNReal (d (e.symm x, e.symm y))
        rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      · change ((e.symm x, e.symm y), (Real.toNNReal (dist x y) : ℝ)) = _
        rw [Real.coe_toNNReal _ dist_nonneg]
    · rintro ⟨q, hq, rfl⟩
      change q ∈ (ST4.fullGraph d : Set ST3.GraphPoint) at hq
      rw [ST4.fullGraph_spec_of P60.FullGraphExists_of] at hq
      have hh : q.height = Real.toNNReal (d (q.first, q.second)) := by
        exact hq
      refine ⟨(e q.first, e q.second), ?_⟩
      change ((e.symm (e q.first), e.symm (e q.second)), dist (e q.first) (e q.second)) =
        ((q.first, q.second), (q.height : ℝ))
      rw [e.symm_apply_apply, e.symm_apply_apply, he, hh,
        Real.coe_toNNReal _ (by rw [← he]; exact dist_nonneg)]

end CriticalFK.F13
