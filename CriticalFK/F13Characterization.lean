import CriticalFK.F13Witness
import CriticalFK.F13CouplingLift
import ParameterizedWalk.Coupling.ProkhorovCoupling

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

theorem witness_of_ghpEDist_lt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {ε : ℝ} (hε : 0 < ε) (h : ghpEDist (μ : Measure X) (ν : Measure Y) < ENNReal.ofReal ε) :
    CouplingWitness (μ : Measure X) (ν : Measure Y) (4 * ε) := by
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp h
  letI : MetricSpace (X ⊕ Y) := a.metric
  letI : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have hl := a.left
  have hr := a.right
  have hc : IsCompact (univ : Set (X ⊕ Y)) := by
    convert (isCompact_range hl.continuous).union (isCompact_range hr.continuous) using 1
    ext z
    cases z <;> simp
  letI : CompactSpace (X ⊕ Y) := ⟨hc⟩
  change max (hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr))
    (levyProkhorovEDist ((μ : Measure X).map Sum.inl) ((ν : Measure Y).map Sum.inr)) < _ at ha
  obtain ⟨hhaus, hpr⟩ := max_lt_iff.mp ha
  obtain ⟨γ, hγ, hγl, hγr, hbad⟩ :=
    ParameterizedWalk.exists_coupling_of_levyProkhorovEDist_lt
      ((μ : Measure X).map Sum.inl) ((ν : Measure Y).map Sum.inr) hε hpr
  letI := hγ
  obtain ⟨π, hπ, hπl, hπr, hpush⟩ := lift_coupling hl.continuous.measurable
    hr.continuous.measurable hγl hγr
  let R : Set (X × Y) := {p | dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2) ≤ 3 * ε}
  have hRm : IsClosed R := isClosed_le
    ((hl.continuous.comp continuous_fst).dist (hr.continuous.comp continuous_snd)) continuous_const
  refine ⟨R, hRm, ⟨?_, ?_⟩, ?_, π, hπ, hπl, hπr, ?_⟩
  · intro x
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hhaus
    refine ⟨y, ?_⟩
    have hy' : dist (Sum.inl x : X ⊕ Y) (Sum.inr y) < ε := by
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (by simpa [edist_dist] using hy)
    change dist _ _ ≤ 3 * ε
    linarith
  · intro y
    have hhaus' : hausdorffEDist (range (Sum.inr : Y → X ⊕ Y)) (range Sum.inl) <
        ENNReal.ofReal ε := by rw [hausdorffEDist_comm]; exact hhaus
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_edist_lt_of_hausdorffEDist_lt
      (mem_range_self y) hhaus'
    refine ⟨x, ?_⟩
    have hx' : dist (Sum.inl x : X ⊕ Y) (Sum.inr y) < ε := by
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (by simpa [edist_dist, dist_comm] using hx)
    change dist _ _ ≤ 3 * ε
    linarith
  · intro p hp q hq
    have hh := dist_dist_dist_le (Sum.inl p.1 : X ⊕ Y) (Sum.inl q.1)
      (Sum.inr p.2) (Sum.inr q.2)
    rw [hl.dist_eq, hr.dist_eq, Real.dist_eq] at hh
    change dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2) ≤ 3 * ε at hp
    change dist (Sum.inl q.1 : X ⊕ Y) (Sum.inr q.2) ≤ 3 * ε at hq
    linarith
  · have hm : Measurable (Prod.map (Sum.inl : X → X ⊕ Y) (Sum.inr : Y → X ⊕ Y)) :=
      hl.continuous.measurable.prodMap hr.continuous.measurable
    have hset : MeasurableSet {p : (X ⊕ Y) × (X ⊕ Y) | 3 * ε ≤ dist p.1 p.2} :=
      measurableSet_le measurable_const (continuous_fst.dist continuous_snd).measurable
    rw [← hpush, Measure.map_apply hm hset] at hbad
    refine (measure_mono ?_).trans hbad
    intro p hp
    change 3 * ε ≤ dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2)
    change ¬dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2) ≤ 3 * ε at hp
    exact (not_le.mp hp).le

/-- An epsilon criterion for extended nonnegative distances, also valid at infinity. -/
theorem tendsto_zero_iff_ofReal {u : ℕ → ℝ≥0∞} :
    Tendsto u atTop (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε := by
  constructor
  · intro h ε hε
    exact h.eventually_le_const (ENNReal.ofReal_pos.mpr hε)
  · intro h
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases ht : ε = ⊤
    · subst ε
      exact Eventually.of_forall fun _ => le_top
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
      simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal hpos

theorem ghp_convergence_iff {X : ℕ → Type*} {Y : Type*}
    [∀ n, MetricSpace (X n)] [MetricSpace Y]
    [∀ n, CompactSpace (X n)] [CompactSpace Y]
    [∀ n, Nonempty (X n)] [Nonempty Y]
    [∀ n, MeasurableSpace (X n)] [MeasurableSpace Y]
    [∀ n, BorelSpace (X n)] [BorelSpace Y]
    (μn : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) :
    Tendsto (fun n => ghpEDist (μn n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop,
        CouplingWitness (μn n : Measure (X n)) (ν : Measure Y) ε := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually_lt_const (ENNReal.ofReal_pos.mpr
      (show 0 < ε / 4 by positivity))] with n hn
    have hw := witness_of_ghpEDist_lt (μn n) ν (by positivity : 0 < ε / 4) hn
    convert hw using 1 <;> ring
  · intro h
    apply tendsto_zero_iff_ofReal.mpr
    intro ε hε
    filter_upwards [h ε hε] with n hn
    exact ghpEDist_le_of_witness hε hn

end CriticalFK.F13
