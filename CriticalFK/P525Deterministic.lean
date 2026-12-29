import CriticalFK.P525Defs
import CriticalFK.P03SphereLength
import CriticalFK.P03SeparatorEssential

/-! Deterministic parts of P525: rational time intervals, boundary subpaths,
and the clearance margin in the original primal-circuit conclusion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P525

theorem nonconstant_of_rational_intervals (t : S19.Trunk)
    (h : ∀ a b : ℚ, 0 < a → a < b → (b : ℝ) < t.lifetime →
      ∃ u ∈ Icc (a : ℝ) b, ∃ v ∈ Icc (a : ℝ) b, t.curve u ≠ t.curve v) :
    t.Nonconstant := by
  intro a b ha hab hb
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  obtain ⟨q', hqq', hq'b⟩ := exists_rat_btwn hqb
  have hq : (0 : ℚ) < q := by exact_mod_cast (ha.trans_lt haq)
  have hqq : q < q' := by exact_mod_cast hqq'
  obtain ⟨u, hu, v, hv, huv⟩ := h q q' hq hqq (hq'b.trans_le hb)
  exact ⟨u, ⟨haq.le.trans hu.1, hu.2.trans hq'b.le⟩,
    v, ⟨haq.le.trans hv.1, hv.2.trans hq'b.le⟩, huv⟩

theorem curveLength_eq_pathLength (d : ST2.SphereDistance) (m : MetricSpace ST2.Sphere)
    (ht : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ST2.Sphere))
    (hm : ∀ x y, m.dist x y = d (x, y)) (p : C(unitInterval, ST2.Sphere)) :
    letI := m.replaceTopology ht.symm
    ST2.curveLength d p = LQGMetric.MetricGeometry.pathLength
      (⟨p, rfl, rfl⟩ : Path (p 0) (p 1)) := by
  letI m' : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  rw [P03.sphere_curveLength_eq_partition]
  have he : (fun x y => ENNReal.ofReal (d (x, y))) =
      (m'.edist : ST2.Sphere → ST2.Sphere → ℝ≥0∞) := by
    funext x y
    rw [m'.edist_dist]
    exact (congrArg ENNReal.ofReal (hm x y)).symm
  rw [he]
  exact (@HigherDimLQGMetric.curveLengthWith_edist ST2.Sphere
    (@PseudoMetricSpace.toPseudoEMetricSpace _ m'.toPseudoMetricSpace)
    (P03.extendSphereCurve p) 0 1)

/-- Any two points of a rectifiable trace can be joined inside that trace,
with no more than its whole length. The endpoints need not be ordered. -/
theorem trace_connection (d : ST2.SphereDistance) (hd : ST2.CompletionAddsMarks d)
    (γ : C(unitInterval, ST1.Sphere)) {x y : ST1.Sphere}
    (hx : x ∈ range γ) (hy : y ∈ range γ) :
    ∃ p : C(unitInterval, ST1.Sphere), p 0 = x ∧ p 1 = y ∧
      range p ⊆ range γ ∧ ST2.curveLength d p ≤ ST2.curveLength d γ := by
  obtain ⟨m, ht, hm, _⟩ := hd
  letI : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  let c : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let p := c.subpath s t
  refine ⟨p.toContinuousMap, p.source, p.target, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨Set.Icc.convexComb s t u, rfl⟩
  · rw [curveLength_eq_pathLength d m ht hm,
      curveLength_eq_pathLength d m ht hm]
    exact P03.pathLength_subpath_le c s t

theorem shortDetours_of_collars (d : ST2.SphereDistance) (E : Finset ST1.Sphere)
    (h : MetricCollars d E) : S19.ShortDetours d E := by
  intro ε hε
  have hh (z : ST1.Sphere) := h.2 z univ isOpen_univ (mem_univ z) ε hε
  choose O γ hopen hconn hz hsub hfront hclosed hinj havoid hlen hdiam using hh
  refine ⟨O, fun z _ => ⟨hopen z, hz z, hdiam z⟩, ?_⟩
  intro z _ x hx y hy
  rw [hfront z] at hx hy
  obtain ⟨p, hp0, hp1, hprange, hplen⟩ := trace_connection d h.1 (γ z) hx hy
  refine ⟨p, hp0, hp1, ?_, hplen.trans_lt (hlen z)⟩
  intro t
  obtain ⟨u, hu⟩ := hprange (mem_range_self t)
  rw [← hu]
  exact havoid z u

theorem smallPrimalCircuits_of_barriers
    (hsurgery : ∀ n (s : S19.FiniteSample n) (w : List (S19.FiniteDart n))
      z r R, 0 < r → r < R → R < 1 →
      Barrier s w z r {y | ST1.rho z y < R} →
      ∃ v : List (S19.FiniteDart n), ∃ O : Set ST1.Sphere,
        CircuitInside s v O z r {y | ST1.rho z y < R} ∧ v.length ≤ w.length)
    {Ω : Type} [MeasurableSpace Ω] (J : S19.JointExtraction Ω)
    (μ : Measure Ω) (b : ℕ → ℝ) (h : SmallBarriers J μ b) :
    S19.SmallPrimalCircuits J μ b := by
  filter_upwards [h] with ω hω
  intro z U hU hz ε hε F hF
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hU z hz
  let R : ℝ := min (R₀ / 2) (1 / 2)
  have hR : 0 < R := lt_min (half_pos hR₀) (by norm_num)
  have hRR : R ≤ R₀ / 2 := min_le_left _ _
  have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨r, hr, hrR, hw⟩ := hω z R hR hR1 ε hε
  refine ⟨r, R₀ / 2, hr, half_pos hR₀, ?_⟩
  filter_upwards [hw] with n hn
  obtain ⟨w, hw, hcost⟩ := hn
  obtain ⟨v, O, hv, hlen⟩ := hsurgery _ (J.sample n ω) w z r R hr hrR hR1 hw
  refine ⟨v, O, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
    hv.2.2.2.2.1, ?_, (by exact_mod_cast hlen : (v.length : ℝ) ≤ w.length).trans hcost, ?_⟩
  · intro y hy
    have hyR : ST1.rho z y < R := hv.2.2.2.2.2 hy
    apply hball
    change dist y z < R₀
    rw [dist_comm]
    change ST1.rho z y < R₀
    exact hyR.trans (by linarith)
  · intro y hy f hf
    have hyO : y ∈ closure O := frontier_subset_closure (hv.2.2.2.1.symm ▸ hy)
    have hyR : ST1.rho z y < R := hv.2.2.2.2.2 hyO
    have hfR : R₀ ≤ ST1.rho z f := by
      by_contra hn
      apply hF f hf
      apply hball
      change dist f z < R₀
      rw [dist_comm]
      exact lt_of_not_ge hn
    have htri : ST1.rho z f ≤ ST1.rho z y + ST1.rho y f := dist_triangle z y f
    linarith

end CriticalFK.P525
