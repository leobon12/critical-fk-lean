import CriticalFK.P527Core
import CriticalFK.P527Read
import CriticalFK.P418Moving

/-! P527: `I01.JointLawTransfer`, pp. 180, 211. The finite observations and the target observation of ONE common
extraction live on one probability space: area and loops converge almost surely (the companions in P10.10),
the mesh by P8.5, the compact graph in probability (P10.10). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace CriticalFK.P527
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The j-th finite observation, read on the common sample space. -/
def seen (x : SpatialData Ω) (j : ℕ) (ω : Ω) : ST3.JointWithMesh :=
  S22.finiteObservation (b (x.index j))⁻¹.toNNReal (x.finite j ω).1

/-- Its limit on the same sample space. -/
def limitSeen (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ≥0) (ω : Ω) : ST3.JointWithMesh :=
  S22.targetObservation D c (x.target ω)

theorem finite_law (x : SpatialData Ω) (hx : IsSpatialExtraction x) (j : ℕ) :
    Measurable (fun ω => (x.finite j ω).1) ∧
      x.law.map (fun ω => (x.finite j ω).1) = ST1.sampleMeasure (ST4.size (x.index j)) := by
  have h := hx.2.2.1 j
  refine ⟨h.1.fst, ?_⟩
  have e : x.law.map (fun ω => (x.finite j ω).1) = (x.law.map (x.finite j)).map Prod.fst :=
    (Measure.map_map measurable_fst h.1).symm
  have h1 : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have h2 : IsProbabilityMeasure seedsLaw :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : SeedKey => seedLaw))
  rw [e, h.2]
  exact measurePreserving_fst.map_eq

theorem seen_measurable (x : SpatialData Ω) (hx : IsSpatialExtraction x) (j : ℕ) :
    Measurable (seen x j) :=
  (P418.U11_7b_of.2.1 _ _).1.comp (finite_law x hx j).1

theorem seen_law (x : SpatialData Ω) (hx : IsSpatialExtraction x) (j : ℕ) :
    x.law.map (seen x j) =
      S22.finiteJointMeasure (ST4.size (x.index j)) (b (x.index j))⁻¹.toNNReal := by
  have h := finite_law x hx j
  unfold S22.finiteJointMeasure
  rw [← h.2, Measure.map_map (P418.U11_7b_of.2.1 _ _).1 h.1]
  rfl

/-- The target observation as a function of field, area and loops. -/
def assemble (D : ST2.DGMetric) (c : ℝ≥0)
    (p : ST2.HMinusOne × ST3.AreaMeasure × ST3.LoopCollection) : ST3.JointWithMesh :=
  (ST3.jointState p.2.1 (ST3.metricGraph (S22.targetMetric D c p.1)) p.2.2, 0)

theorem assemble_measurable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    (c : ℝ≥0) : Measurable (assemble D c) :=
  Measurable.prodMk ((ST3.jointState_measurable_iff _ _ _).mpr ⟨measurable_snd.fst,
    ST3.metricGraph_continuous.measurable.comp
      ((P418.targetMetric_measurable hD c).comp measurable_fst), measurable_snd.snd⟩)
    measurable_const

theorem limitSeen_law (x : SpatialData Ω) (hx : IsSpatialExtraction x) {ξ : Ioi (0 : ℝ)}
    {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) (c : ℝ≥0)
    (h : (jointExtraction x D c).Companions x.law) :
    Measurable (limitSeen x D c) ∧ x.law.map (limitSeen x D c) = S22.targetJointMeasure D c := by
  have hl := companions_law x D c h
  have ht : Measurable (fun ω => triple (x.target ω)) :=
    triple_measurable.comp ((state_measurable x hx.2.2.2.1).prodMk hl.1)
  have ha := assemble_measurable hD c
  refine ⟨ha.comp ht, ?_⟩
  have k := congrArg (Measure.map (assemble D c)) hl.2
  rw [Measure.map_map ha ht, Measure.map_map ha triple_measurable] at k
  exact k

/-- P8.5 in the form which is used: the mesh coordinate tends to zero. -/
theorem mesh_tendsto (hP : P8_5) (x : SpatialData Ω) (hx : IsCommonExtraction x) :
    ∀ᵐ ω ∂x.law, Tendsto (fun j => (seen x j ω).2) atTop (𝓝 0) := by
  filter_upwards [triangles_small hP x hx] with ω hω
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hω (ε / 2) (half_pos hε)] with j hj
  have := mesh_le (x.finite j ω).1 (b (x.index j))⁻¹.toNNReal (half_pos hε).le
    fun t p q => (hj t p q).le
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact this.trans_lt (half_lt_self hε)

/-- P10.10 in the form which is used: the compact graphs converge in probability. -/
theorem graph_tendsto (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ≥0)
    (h : S19.P10_10 A (jointExtraction x D c) x.law) :
    TendstoInMeasure x.law (fun j ω => ST3.jointGraph (seen x j ω).1) atTop
      (fun ω => ST3.jointGraph (limitSeen x D c ω).1) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.2.2.2.2 (ε / 2) (half_pos hε)) (fun _ => zero_le) fun j => measure_mono fun ω hω hc => ?_
  have := graph_dist_le (x.finite j ω).1 D (x.state ω).1 c (b (x.index j)) (half_pos hε).le hc
  exact absurd (le_trans hω this) (not_le.mpr (half_lt_self hε))

theorem JointLawTransfer_of (h1 : CriticalFK.I01.P8_5) : CriticalFK.I01.JointLawTransfer := by
  intro Ω _ x hx ξ D hD c _ hp
  have := hx.1.2.1
  have hc := hp.2.2.2.1
  have hl := limitSeen_law x hx.1 hD c hc
  have ht := companions_tendsto x D c hc fun j => (b (x.index j))⁻¹.toNNReal
  have key := joint_weakLimit x.law (seen x) (limitSeen x D c) (seen_measurable x hx.1) hl.1
    (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2) (mesh_tendsto h1 x hx)
    (graph_tendsto x D c hp)
  rw [hl.2] at key
  simpa only [seen_law x hx.1] using key

#print axioms JointLawTransfer_of
end CriticalFK.P527
