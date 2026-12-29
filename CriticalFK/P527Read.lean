import CriticalFK.S22DefsJoint
import CriticalFK.P418Target
import CriticalFK.P526Contact
import CriticalFK.P589NullCopy
import CriticalFK.P46ChartReads

/-! P527: the companions, the mesh and the graph of `I01.jointExtraction` in the coordinates of
`S22.finiteObservation` and `S22.targetObservation` (one uniformization, one space of loops: ST4, ST3). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P527
open I01

/-! ### One finite map -/

theorem place_eq {n : ℕ} (s : S19.FiniteSample n) (z) :
    P526.place s z = ST4.uniformization (ST1.representative s.1).1 s.2 z :=
  P508.placement_apply _ _ _

/-- The mesh coordinate is at most a common bound for the diameters of all triangles. -/
theorem mesh_le {n : ℕ} (s : S19.FiniteSample n) (a : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ (t : ST1.Flag (S19.size n)) (p q : ST1.Triangle),
      dist (P526.place s (ST1.flagInclusion _ t p)) (P526.place s (ST1.flagInclusion _ t q)) ≤ ε) :
    ((S22.finiteObservation a s).2 : ℝ) ≤ ε := by
  change ((ST4.flagMesh (ST1.representative s.1).1 s.2 : ℝ≥0) : ℝ) ≤ ε
  unfold ST4.flagMesh
  rw [Real.coe_toNNReal', max_le_iff]
  refine ⟨csSup_le (range_nonempty _) ?_, hε⟩
  rintro _ ⟨t, rfl⟩
  refine Metric.diam_le_of_forall_dist_le hε ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have := h t p q
  rwa [place_eq, place_eq] at this

/-- `S19.GraphClose` bounds the Hausdorff distance of the two compact graphs of ST3. -/
theorem graph_dist_le {n : ℕ} (s : S19.FiniteSample n) (D : ST2.DGMetric) (H : ST2.HMinusOne)
    (c : ℝ≥0) (b : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : S19.GraphClose s (ST2.criticalMetric D H) c b ε) :
    dist (S22.finiteGraphInTarget s b⁻¹.toNNReal) (ST3.metricGraph (S22.targetMetric D c H)) ≤ ε := by
  have key (z w : ST3.Sphere) :
      (⟨z, w, ((c : ℝ) * ST2.criticalMetric D H (z, w)).toNNReal⟩ : ST3.GraphPoint) ∈
        (ST3.metricGraph (S22.targetMetric D c H) : Set ST3.GraphPoint) := by
    rw [ST3.metricGraph_coe]
    exact Real.toNNReal_mul c.2
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist hε ?_ ?_
  · rintro _ ⟨uv, rfl⟩
    obtain ⟨z, w, hzw⟩ := h.1 _ ⟨uv, rfl⟩
    exact ⟨_, key z w, hzw.le⟩
  · intro p hp
    rw [ST3.metricGraph_coe] at hp
    obtain ⟨_, ⟨uv, rfl⟩, hq⟩ := h.2 p.first p.second
    refine ⟨_, ⟨uv, rfl⟩, ?_⟩
    have hh : p = ⟨p.first, p.second,
        ((c : ℝ) * ST2.criticalMetric D H (p.first, p.second)).toNNReal⟩ := by
      have e : p.height = ((c : ℝ) * ST2.criticalMetric D H (p.first, p.second)).toNNReal :=
        Eq.trans hp (Real.toNNReal_mul c.2).symm
      cases p
      exact congrArg _ e
    rw [dist_comm, hh]
    exact hq.le

/-! ### The common sample space -/

variable {Ω : Type} [MeasurableSpace Ω]

theorem state_measurable (x : SpatialData Ω) (h : Measurable x.limit) : Measurable x.state :=
  P46.measurable_resampledState.comp (h.fst.fst.prodMk h.snd)

/-- P8.5: all triangles become small in the normalized drawings. (The argument of `P526.flagFine_ae`, repeated to
stay independent of that plan.) -/
theorem triangles_small (hP : P8_5) (x : SpatialData Ω) (hx : IsCommonExtraction x) :
    ∀ᵐ ω ∂x.law, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ (t : ST1.Flag (S19.size (x.index j))) (p q : ST1.Triangle),
        dist (P526.place (x.finite j ω).1 (ST1.flagInclusion _ t p))
          (P526.place (x.finite j ω).1 (ST1.flagInclusion _ t q)) < ε := by
  filter_upwards [hP.1 Ω x hx, hx.1.2.2.2.2.2] with ω hc hs ε hε
  have huc : UniformContinuous (S16.prescribedNormalization (x.marks ω)) :=
    CompactSpace.uniformContinuous_of_continuous (Homeomorph.continuous _)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by linarith)
  have hu := Metric.tendstoUniformly_iff.mp hc.1 (ε / 3) (by linarith)
  filter_upwards [hu, hs.2.1 δ hδ] with j hj hm t p q
  have key : ∀ z, P526.place (x.finite j ω).1 z = x.coordinate ω j (x.placement ω j z) := by
    intro z
    refine Eq.trans ?_ (P589.coordinate_exact x ω j _).symm
    refine (P508.placement_apply _ _ _).trans ?_
    exact congrArg _ ((x.placement ω j).symm_apply_apply z).symm
  rw [key, key]
  have h1 := hj (x.placement ω j (ST1.flagInclusion _ t p))
  have h2 := hj (x.placement ω j (ST1.flagInclusion _ t q))
  have h3 := hd (hm t p q)
  rw [dist_comm] at h1
  refine (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h1 h3) h2).trans_eq ?_)
  ring

/-- Area and loops of the finite maps converge to the companions, in the coordinates of S22. -/
theorem companions_tendsto (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ)
    (h : (jointExtraction x D c).Companions x.law) (a : ℕ → ℝ≥0) :
    ∀ᵐ ω ∂x.law,
      Tendsto (fun j => ST3.jointArea (S22.finiteObservation (a j) (x.finite j ω).1).1) atTop
        (𝓝 (x.state ω).2) ∧
      Tendsto (fun j => ST3.jointLoops (S22.finiteObservation (a j) (x.finite j ω).1).1) atTop
        (𝓝 (x.loops ω)) := by
  exact h.2.2.2

/-- Field, area and loops, as an ordinary triple. -/
def triple (z : ST2.State × ST3.LoopCollection) :
    ST2.HMinusOne × ST3.AreaMeasure × ST3.LoopCollection := (z.1.1, z.1.2, z.2)

theorem triple_measurable : Measurable triple :=
  (P418.state_fst.comp measurable_fst).prodMk
    ((P418.state_snd.comp measurable_fst).prodMk measurable_snd)

/-- The companions have the law of the target: field and area of the sphere, an independent CLE. -/
theorem companions_law (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ)
    (h : (jointExtraction x D c).Companions x.law) :
    Measurable x.loops ∧ x.law.map (fun ω => triple (x.target ω)) =
      ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
        triple :=
  ⟨h.2.1, h.2.2.1⟩

end CriticalFK.P527
