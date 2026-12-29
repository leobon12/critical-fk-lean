import CriticalFK.P60Graphs
import CriticalFK.ST4GHP
import CriticalFK.F13Readout

/-! Continuous metrics on the fixed compact sphere form a Borel set. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace CriticalFK.F13

/-- The metric axioms, read on the space of continuous distance functions. -/
def SphereMetricCode (d : ST2.SphereDistance) : Prop :=
  (∀ x, d (x, x) = 0) ∧ (∀ x y, d (x, y) = d (y, x)) ∧
  (∀ x y z, d (x, z) ≤ d (x, y) + d (y, z)) ∧
  (∀ x y, x ≠ y → 0 < d (x, y))

theorem measurableSet_sphere_positive :
    MeasurableSet {d : ST2.SphereDistance | ∀ x y, x ≠ y → 0 < d (x, y)} := by
  have e : {d : ST2.SphereDistance | ∀ x y, x ≠ y → 0 < d (x, y)} =
      ⋂ n : ℕ, ⋃ m : ℕ, {d | ∀ x y : ST3.Sphere,
        1 / ((n : ℝ) + 1) ≤ dist x y → 1 / ((m : ℝ) + 1) ≤ d (x, y)} := by
    ext d
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hd n
      let S : Set (ST3.Sphere × ST3.Sphere) :=
        {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}
      have hS : IsCompact S := (isClosed_le continuous_const continuous_dist).isCompact
      rcases S.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, fun x y h => absurd (show (x, y) ∈ S from h)
          (h0 ▸ notMem_empty _)⟩
      · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn h0 d.continuous.continuousOn
        have hpos : 0 < d p := hd p.1 p.2 fun e => by
          have h1 : 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 := hp
          rw [e, dist_self] at h1
          exact absurd h1 (not_le.2 (by positivity))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact ⟨m, fun x y h => hm.le.trans (hmin (show (x, y) ∈ S from h))⟩
    · intro h x y hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      obtain ⟨m, hm⟩ := h n
      exact (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans_le (hm x y hn.le)
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    IsClosed.measurableSet ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_eval_const (x, y))

theorem measurableSet_sphereMetricCode : MeasurableSet {d | SphereMetricCode d} := by
  have h0 : IsClosed {d : ST2.SphereDistance | ∀ x, d (x, x) = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval_const (x, x)) continuous_const
  have hs : IsClosed {d : ST2.SphereDistance | ∀ x y, d (x, y) = d (y, x)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_eval_const (x, y)) (continuous_eval_const (y, x))
  have ht : IsClosed {d : ST2.SphereDistance |
      ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_le (continuous_eval_const (x, z))
        ((continuous_eval_const (x, y)).add (continuous_eval_const (y, z)))
  exact h0.measurableSet.inter
    (hs.measurableSet.inter (ht.measurableSet.inter measurableSet_sphere_positive))

/-- The raw metric has the prescribed distance; compatibility is proved below. -/
@[instance_reducible]
def sphereCodeMetric (d : ST2.SphereDistance) (hd : SphereMetricCode d) :
    MetricSpace ST3.Sphere where
  dist x y := d (x, y)
  dist_self := hd.1
  dist_comm := hd.2.1
  dist_triangle := hd.2.2.1
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    exact (ne_of_gt (hd.2.2.2 x y hne)) h

/-- A continuous separating distance on a compact space gives its original topology. -/
theorem sphereCodeMetric_topology (d : ST2.SphereDistance) (hd : SphereMetricCode d) :
    (sphereCodeMetric d hd).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ST3.Sphere) := by
  let m := sphereCodeMetric d hd
  have hc : @Continuous ST3.Sphere ST3.Sphere inferInstance
      m.toUniformSpace.toTopologicalSpace (Equiv.refl _) := by
    exact (@continuous_iff_continuous_dist ST3.Sphere ST3.Sphere
      m.toPseudoMetricSpace inferInstance (Equiv.refl _)).2 d.continuous
  have ht : @T2Space ST3.Sphere m.toUniformSpace.toTopologicalSpace := by
    letI := m
    infer_instance
  let h := @Continuous.homeoOfEquivCompactToT2 ST3.Sphere ST3.Sphere
    inferInstance m.toUniformSpace.toTopologicalSpace inferInstance ht (Equiv.refl _) hc
  rcases @Homeomorph.isEmbedding ST3.Sphere ST3.Sphere
    inferInstance m.toUniformSpace.toTopologicalSpace h with ⟨⟨he⟩, _⟩
  change _ = TopologicalSpace.induced id m.toUniformSpace.toTopologicalSpace at he
  simpa only [induced_id] using he.symm

/-- The compatible metric keeps the sphere's topology definitionally. -/
@[instance_reducible]
def sphereCompatibleMetric (d : ST2.SphereDistance) (hd : SphereMetricCode d) :
    MetricSpace ST3.Sphere :=
  (sphereCodeMetric d hd).replaceTopology (sphereCodeMetric_topology d hd).symm

end CriticalFK.F13
