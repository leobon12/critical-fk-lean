import CriticalFK.F13Deterministic

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

theorem compact_embedding_modulus {S Y : Type*} [MetricSpace S] [MetricSpace Y]
    [CompactSpace Y] {j : Y → S} (hj : Continuous j) (hinj : Function.Injective j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y z, dist (j y) (j z) < δ → dist y z < ε := by
  let e : Y ≃ₜ range j := (Continuous.isClosedEmbedding hj hinj).isEmbedding.toHomeomorph
  letI : CompactSpace (range j) := isCompact_iff_compactSpace.mp (isCompact_range hj)
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) ε hε
  refine ⟨δ, hδ, fun y z hyz => ?_⟩
  have h := hm (a := e y) (b := e z) hyz
  simpa using h

theorem graph_relation_of_close {S X Y : Type*} [MetricSpace S]
    [MetricSpace X] [MetricSpace Y] (i : X → S) (j : Y → S)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hmod : ∀ y z, dist (j y) (j z) < 3 * δ → dist y z < ε / 3)
    (hgraph : hausdorffEDist (distanceGraph i dist) (distanceGraph j dist) < ENNReal.ofReal δ) :
    IsCorrespondence {p : X × Y | dist (i p.1) (j p.2) ≤ δ} ∧
      DistortionLE {p : X × Y | dist (i p.1) (j p.2) ≤ δ} (2 * ε) := by
  have near (x x' : X) : ∃ y y', dist (i x) (j y) < δ ∧ dist (i x') (j y') < δ ∧
      |dist x x' - dist y y'| < δ := by
    obtain ⟨_, ⟨⟨y, y'⟩, rfl⟩, hd⟩ := exists_edist_lt_of_hausdorffEDist_lt
      (show ((i x, i x'), dist x x') ∈ distanceGraph i dist from ⟨(x, x'), rfl⟩) hgraph
    have hh : dist ((i x, i x'), dist x x') ((j y, j y'), dist y y') < δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ).mp (by simpa [edist_dist] using hd)
    rcases max_lt_iff.mp hh with ⟨hh, hz⟩
    exact ⟨y, y', (max_lt_iff.mp hh).1, (max_lt_iff.mp hh).2, hz⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, _, hy, _⟩ := near x x
    exact ⟨y, hy.le⟩
  · intro y
    have hg := hgraph
    rw [hausdorffEDist_comm] at hg
    obtain ⟨_, ⟨⟨x, x'⟩, rfl⟩, hd⟩ := exists_edist_lt_of_hausdorffEDist_lt
      (show ((j y, j y), dist y y) ∈ distanceGraph j dist from ⟨(y, y), rfl⟩) hg
    have hh : dist ((j y, j y), dist y y) ((i x, i x'), dist x x') < δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ).mp (by simpa [edist_dist] using hd)
    refine ⟨x, ?_⟩
    change dist (i x) (j y) ≤ δ
    rw [dist_comm]
    exact ((le_max_left _ _).trans ((le_max_left _ _).trans hh.le))
  · intro p hp q hq
    obtain ⟨y, z, hy, hz, hd⟩ := near p.1 q.1
    have hpy : dist p.2 y < ε / 3 := hmod _ _ (by
      have ht := dist_triangle (j p.2) (i p.1) (j y)
      rw [dist_comm (j p.2) (i p.1)] at ht
      change dist (i p.1) (j p.2) ≤ δ at hp
      linarith)
    have hqz : dist q.2 z < ε / 3 := hmod _ _ (by
      have ht := dist_triangle (j q.2) (i q.1) (j z)
      rw [dist_comm (j q.2) (i q.1)] at ht
      change dist (i q.1) (j q.2) ≤ δ at hq
      linarith)
    have hd' : |dist y z - dist p.2 q.2| ≤ dist p.2 y + dist q.2 z := by
      simpa only [Real.dist_eq, dist_comm] using dist_dist_dist_le y z p.2 q.2
    have ht := abs_sub_le (dist p.1 q.1) (dist y z) (dist p.2 q.2)
    linarith

/-- Graph and weak-measure convergence work for every compact embedded limit,
including finite limits and limits with proper carrier subsets. -/
theorem compact_embedded_ghp_convergence {S Y : Type*} {X : ℕ → Type*}
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (j : Y → S) (hj : Continuous j) (hinj : Function.Injective j)
    (i : ∀ n, X n → S) (hi : ∀ n, Continuous (i n))
    (η : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y)
    (harea : Tendsto (fun n => (η n).map (i n)) atTop (𝓝 (ν.map j)))
    (hgraph : Tendsto (fun n => hausdorffEDist (distanceGraph (i n) dist)
      (distanceGraph j dist)) atTop (𝓝 0)) :
    Tendsto (fun n => ghpEDist (η n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0) := by
  haveI : Nonempty Y := nonempty_of_isProbabilityMeasure (ν : Measure Y)
  haveI : ∀ n, Nonempty (X n) := fun n => nonempty_of_isProbabilityMeasure (η n : Measure (X n))
  apply (ghp_convergence_iff η ν).mpr
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := compact_embedding_modulus hj hinj (show 0 < ε / 3 by positivity)
  let t : ℝ := min (δ / 4) ε
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t ≤ ε := min_le_right _ _
  have htδ : 3 * t < δ := by have := min_le_left (δ / 4) ε; dsimp [t]; linarith
  have hpr := (weak_iff_prokhorov _ _).mp harea
  filter_upwards [hgraph.eventually_lt_const (ENNReal.ofReal_pos.mpr ht),
    hpr.eventually_lt_const (ENNReal.ofReal_pos.mpr (show 0 < t / 4 by positivity))]
    with n hg ha
  obtain ⟨hcov, hdis⟩ := graph_relation_of_close (i n) j ht htε
    (fun y z h => hm y z (h.trans htδ)) hg
  obtain ⟨γ, hγ, hγl, hγr, hbad⟩ := ParameterizedWalk.exists_coupling_of_levyProkhorovEDist_lt
    (((η n).map (i n)) : Measure S) ((ν.map j) : Measure S) (by positivity : 0 < t / 4) ha
  letI := hγ
  obtain ⟨π, hπ, hπl, hπr, hpush⟩ := lift_coupling (hi n).measurable hj.measurable hγl hγr
  let R : Set (X n × Y) := {p | dist (i n p.1) (j p.2) ≤ t}
  refine ⟨R, isClosed_le (((hi n).comp continuous_fst).dist (hj.comp continuous_snd))
    continuous_const, hcov, hdis, π, hπ, hπl, hπr, ?_⟩
  have hset : MeasurableSet {p : S × S | 3 * (t / 4) ≤ dist p.1 p.2} :=
    measurableSet_le measurable_const (continuous_fst.dist continuous_snd).measurable
  rw [← hpush, Measure.map_apply ((hi n).measurable.prodMap hj.measurable) hset] at hbad
  have hsub : Rᶜ ⊆ Prod.map (i n) j ⁻¹' {p : S × S | 3 * (t / 4) ≤ dist p.1 p.2} := by
    intro p hp
    have hp' : t < dist (i n p.1) (j p.2) := not_le.mp hp
    change 3 * (t / 4) ≤ dist (i n p.1) (j p.2)
    linarith
  refine (measure_mono hsub).trans (hbad.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  linarith

end CriticalFK.F13
