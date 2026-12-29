import CriticalFK.F13Graph
import CriticalFK.F13Weak
import CriticalFK.F13Characterization

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- The embedded graph and embedded vertex measures alone determine the
intrinsic metric-measure limit. In particular, no full support is needed. -/
theorem embedded_ghp_convergence {S Y : Type*} {X : ℕ → Type*}
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (e : Y ≃ₜ S) (i : ∀ n, X n → S) (hi : ∀ n, Continuous (i n))
    (η : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y)
    (harea : Tendsto (fun n => (η n).map (i n)) atTop (𝓝 (ν.map e)))
    (hgraph : Tendsto (fun n => hausdorffEDist (distanceGraph (i n) dist)
      (distanceGraph id (fun x y => dist (e.symm x) (e.symm y)))) atTop (𝓝 0)) :
    Tendsto (fun n => ghpEDist (η n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0) := by
  haveI : Nonempty Y := nonempty_of_isProbabilityMeasure (ν : Measure Y)
  haveI : ∀ n, Nonempty (X n) := fun n => nonempty_of_isProbabilityMeasure (η n : Measure (X n))
  apply (ghp_convergence_iff η ν).mpr
  intro ε hε
  let D : S × S → ℝ := fun p => dist (e.symm p.1) (e.symm p.2)
  have hD : Continuous D :=
    (e.symm.continuous.comp continuous_fst).dist (e.symm.continuous.comp continuous_snd)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hD) ε hε
  let t : ℝ := min (δ / 2) (ε / 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have htε : t ≤ ε := (min_le_right _ _).trans (by linarith)
  have hpr := (weak_iff_prokhorov _ _).mp harea
  have hevent := hpr.eventually_lt_const (ENNReal.ofReal_pos.mpr
    (show 0 < t / 4 by positivity))
  filter_upwards [graph_uniform i (fun _ => dist) D hD hgraph ε hε,
    graph_dense i (fun _ => dist) D hgraph t ht, hevent] with n herr hdense hsmall
  obtain ⟨γ, hγ, hγl, hγr, hbad⟩ :=
    ParameterizedWalk.exists_coupling_of_levyProkhorovEDist_lt
      (((η n).map (i n)) : Measure S) ((ν.map e) : Measure S)
      (by positivity : 0 < t / 4) hsmall
  letI := hγ
  obtain ⟨π, hπ, hπl, hπr, hpush⟩ := lift_coupling (hi n).measurable
    e.continuous.measurable hγl hγr
  let R : Set (X n × Y) := {p | dist (i n p.1) (e p.2) ≤ t}
  have hRm : IsClosed R := isClosed_le
    (((hi n).comp continuous_fst).dist (e.continuous.comp continuous_snd)) continuous_const
  refine ⟨R, hRm, ⟨?_, ?_⟩, ?_, π, hπ, hπl, hπr, ?_⟩
  · intro x
    refine ⟨e.symm (i n x), ?_⟩
    change dist (i n x) (e (e.symm (i n x))) ≤ t
    simpa only [e.apply_symm_apply, dist_self] using ht.le
  · intro y
    obtain ⟨x, hx⟩ := hdense (e y)
    exact ⟨x, hx.le⟩
  · intro p hp q hq
    have hclose : dist (i n p.1, i n q.1) (e p.2, e q.2) < δ := by
      exact max_lt (lt_of_le_of_lt hp htδ) (lt_of_le_of_lt hq htδ)
    have hmod' := hmod hclose
    have hmod'' : |D (i n p.1, i n q.1) - dist p.2 q.2| < ε := by
      simpa only [Real.dist_eq, D, e.symm_apply_apply] using hmod'
    have herr' := herr p.1 q.1
    calc
      |dist p.1 q.1 - dist p.2 q.2| ≤
          |dist p.1 q.1 - D (i n p.1, i n q.1)| +
            |D (i n p.1, i n q.1) - dist p.2 q.2| := abs_sub_le _ _ _
      _ ≤ 2 * ε := by linarith
  · have hm : Measurable (Prod.map (i n) e) :=
      (hi n).measurable.prodMap e.continuous.measurable
    have hset : MeasurableSet {p : S × S | 3 * (t / 4) ≤ dist p.1 p.2} :=
      measurableSet_le measurable_const (continuous_fst.dist continuous_snd).measurable
    rw [← hpush, Measure.map_apply hm hset] at hbad
    have hsub : Rᶜ ⊆ Prod.map (i n) e ⁻¹' {p : S × S | 3 * (t / 4) ≤ dist p.1 p.2} := by
      intro p hp
      have hp' : t < dist (i n p.1) (e p.2) := not_le.mp hp
      change 3 * (t / 4) ≤ dist (i n p.1) (e p.2)
      linarith
    refine (measure_mono hsub).trans (hbad.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    linarith

theorem corollary13_deterministic {S Y : Type*} {X : ℕ → Type*}
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (e : Y ≃ₜ S) (i : ∀ n, X n → S) (hi : ∀ n, Continuous (i n))
    (p : ∀ n, S → X n) (hp : ∀ n, Measurable (p n))
    (μn : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure Y)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hmesh : ∀ n z, dist (i n (p n z)) z ≤ r n)
    (harea : Tendsto μn atTop (𝓝 (ν.map e)))
    (hgraph : Tendsto (fun n => hausdorffEDist (distanceGraph (i n) dist)
      (distanceGraph id (fun x y => dist (e.symm x) (e.symm y)))) atTop (𝓝 0)) :
    Tendsto (fun n => ghpEDist ((μn n).map (p n) : Measure (X n)) (ν : Measure Y))
      atTop (𝓝 0) := by
  apply embedded_ghp_convergence e i hi (fun n => (μn n).map (p n)) ν _ hgraph
  have hproj := projection_weak μn (ν.map e) (fun n => i n ∘ p n)
    (fun n => (hi n).measurable.comp (hp n)) r hr hmesh harea
  have heq : (fun n => ((μn n).map (p n)).map (i n)) =
      (fun n => (μn n).map (i n ∘ p n)) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (hi n).measurable (hp n)
  rw [heq]
  exact hproj

end CriticalFK.F13
