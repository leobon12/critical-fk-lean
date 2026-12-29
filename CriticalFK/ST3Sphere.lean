import IGBlueprint.Lib.CurveBorel
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! ST3 statement interface: the round sphere and the page 4 product metric.
Theorems with omitted proofs are obligations of this statement task. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace CriticalFK.ST3

/-- The Riemann sphere, with its usual one-point-compactification topology. -/
abbrev Sphere := OnePoint ℂ

/-- Great-circle distance on the unit round sphere, not the chordal distance. -/
abbrev rho : Sphere → Sphere → ℝ := IGBlueprint.sdist

theorem spherical_open_iff (s : Set Sphere) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, rho x y < ε → y ∈ s := by
  letI := IGBlueprint.Lib.CurveBorel.sphMetric
  constructor
  · intro hs x hx
    rcases Metric.isOpen_iff.mp hs x hx with ⟨ε, hε, hball⟩
    refine ⟨ε, hε, fun y hy => hball ?_⟩
    exact (IGBlueprint.Lib.CurveBorel.dist_le_sdist y x).trans_lt
      (by simpa only [rho, IGBlueprint.Lib.CurveBorel.sdist_comm] using hy)
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro x hx
    rcases hs x hx with ⟨ε, hε, hball⟩
    refine ⟨ε / (Real.pi / 2), by positivity, fun y hy => hball y ?_⟩
    have hp : 0 < Real.pi / 2 := by positivity
    have hy' : Real.pi / 2 * dist x y < ε := by
      rw [Metric.mem_ball, dist_comm] at hy
      simpa only [mul_comm] using (lt_div_iff₀ hp).mp hy
    exact (IGBlueprint.Lib.CurveBorel.sdist_le_dist x y).trans_lt hy'



theorem spherical_separates (x y : Sphere) : rho x y = 0 → x = y := by
  intro h
  apply IGBlueprint.Lib.CurveBorel.eq_of_sarg_eq_zero
  have hle := IGBlueprint.Lib.CurveBorel.two_sarg_le_sdist x y
  have hge := IGBlueprint.Lib.CurveBorel.sarg_nonneg x y
  change IGBlueprint.sdist x y = 0 at h
  linarith


/-- This instance preserves the pre-existing topology definitionally. -/
instance sphereMetric : MetricSpace Sphere :=
  MetricSpace.ofDistTopology rho
    IGBlueprint.Lib.CurveBorel.sdist_self
    IGBlueprint.Lib.CurveBorel.sdist_comm
    IGBlueprint.Lib.CurveBorel.sdist_triangle spherical_open_iff spherical_separates

instance sphereBorel : BorelSpace Sphere := ⟨rfl⟩
instance sphereSecondCountable : SecondCountableTopology Sphere :=
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- `R/Z` is the parameter circle; its homeomorphisms allow both orientations. -/
abbrev LoopCircle := AddCircle (1 : ℝ)

/-- Borel probability measures with Mathlib's weak topology. -/
abbrev AreaMeasure := ProbabilityMeasure Sphere
instance areaMeasurable : MeasurableSpace AreaMeasure := borel AreaMeasure
instance areaBorel : BorelSpace AreaMeasure := ⟨rfl⟩

/-- A separate type prevents the default maximum product metric being used. -/
structure GraphPoint where
  first : Sphere
  second : Sphere
  height : ℝ≥0

def graphPointDist (p q : GraphPoint) : ℝ :=
  rho p.first q.first + rho p.second q.second + |(p.height : ℝ) - q.height|

theorem graphPointDist_properties :
    (∀ p, graphPointDist p p = 0) ∧
    (∀ p q, graphPointDist p q = graphPointDist q p) ∧
    (∀ p q r, graphPointDist p r ≤ graphPointDist p q + graphPointDist q r) ∧
    (∀ p q, graphPointDist p q = 0 → p = q) := by
  have hn (x y : Sphere) : 0 ≤ rho x y :=
    (mul_nonneg (by norm_num) (IGBlueprint.Lib.CurveBorel.sarg_nonneg x y)).trans
      (IGBlueprint.Lib.CurveBorel.two_sarg_le_sdist x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    simp [graphPointDist, show ∀ x : Sphere, rho x x = 0 from dist_self]
  · intro p q
    simp only [graphPointDist, IGBlueprint.Lib.CurveBorel.sdist_comm p.first q.first,
      IGBlueprint.Lib.CurveBorel.sdist_comm p.second q.second, abs_sub_comm]
  · intro p q r
    have h₁ := IGBlueprint.Lib.CurveBorel.sdist_triangle p.first q.first r.first
    have h₂ := IGBlueprint.Lib.CurveBorel.sdist_triangle p.second q.second r.second
    have h₃ := abs_sub_le (p.height : ℝ) q.height r.height
    dsimp [graphPointDist]
    linarith
  · intro p q h
    have h₁ := hn p.first q.first
    have h₂ := hn p.second q.second
    have h₃ := abs_nonneg ((p.height : ℝ) - q.height)
    have e₁ : p.first = q.first := spherical_separates _ _ (by
      dsimp [graphPointDist] at h; linarith)
    have e₂ : p.second = q.second := spherical_separates _ _ (by
      dsimp [graphPointDist] at h; linarith)
    have e₃ : p.height = q.height := NNReal.coe_injective (sub_eq_zero.mp
      (abs_eq_zero.mp (by dsimp [graphPointDist] at h; linarith)))
    cases p
    cases q
    simp_all


instance graphPointMetric : MetricSpace GraphPoint where
  dist := graphPointDist
  dist_self := graphPointDist_properties.1
  dist_comm := graphPointDist_properties.2.1
  dist_triangle := graphPointDist_properties.2.2.1
  eq_of_dist_eq_zero := graphPointDist_properties.2.2.2 _ _

instance graphPointMeasurable : MeasurableSpace GraphPoint := borel GraphPoint
instance graphPointBorel : BorelSpace GraphPoint := ⟨rfl⟩

theorem graphPoint_product_homeomorph :
    ∃ e : GraphPoint ≃ₜ (Sphere × Sphere × ℝ≥0),
      ∀ p, e p = (p.first, p.second, p.height) := by
  let e : GraphPoint ≃ (Sphere × Sphere × ℝ≥0) :=
    { toFun := fun p => (p.first, p.second, p.height)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩ }
  have hf : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change max (rho p.first q.first)
      (max (rho p.second q.second) |(p.height : ℝ) - q.height|) ≤
      1 * (rho p.first q.first + rho p.second q.second + |(p.height : ℝ) - q.height|)
    have h₁ := dist_nonneg (x := p.first) (y := q.first)
    have h₂ := dist_nonneg (x := p.second) (y := q.second)
    change 0 ≤ rho p.first q.first at h₁
    change 0 ≤ rho p.second q.second at h₂
    have h₃ := abs_nonneg ((p.height : ℝ) - q.height)
    rw [one_mul, max_le_iff, max_le_iff]
    constructor
    · linarith
    · constructor <;> linarith
  have hg : LipschitzWith 3 e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change rho p.1 q.1 + rho p.2.1 q.2.1 + |(p.2.2 : ℝ) - q.2.2| ≤
      3 * max (rho p.1 q.1) (max (rho p.2.1 q.2.1) |(p.2.2 : ℝ) - q.2.2|)
    have h₁ := le_max_left (rho p.1 q.1)
      (max (rho p.2.1 q.2.1) |(p.2.2 : ℝ) - q.2.2|)
    have h₂ := (le_max_left (rho p.2.1 q.2.1) |(p.2.2 : ℝ) - q.2.2|).trans
      (le_max_right (rho p.1 q.1) _)
    have h₃ := (le_max_right (rho p.2.1 q.2.1) |(p.2.2 : ℝ) - q.2.2|).trans
      (le_max_right (rho p.1 q.1) _)
    linarith
  exact ⟨⟨e, hf.continuous, hg.continuous⟩, fun _ => rfl⟩


/-- All compact sets, including empty, with the extended Hausdorff metric. -/
abbrev CompactSet := TopologicalSpace.Compacts GraphPoint
instance compactSetMeasurable : MeasurableSpace CompactSet := borel CompactSet
instance compactSetBorel : BorelSpace CompactSet := ⟨rfl⟩

/-- The nonempty component has the ordinary, finite Hausdorff metric. -/
abbrev DistanceGraph := TopologicalSpace.NonemptyCompacts GraphPoint
instance distanceGraphMeasurable : MeasurableSpace DistanceGraph := borel DistanceGraph
instance distanceGraphBorel : BorelSpace DistanceGraph := ⟨rfl⟩

def hausdorffDistance (K L : DistanceGraph) : ℝ := dist K L
def hausdorffExtendedDistance (K L : CompactSet) : ℝ≥0∞ := edist K L

theorem hausdorffDistance_eq (K L : DistanceGraph) :
    hausdorffDistance K L = Metric.hausdorffDist (K : Set GraphPoint) L := by
  rfl


theorem hausdorffExtendedDistance_eq (K L : CompactSet) :
    hausdorffExtendedDistance K L = Metric.hausdorffEDist (K : Set GraphPoint) L := by
  rfl


theorem compactSet_metrizable : TopologicalSpace.MetrizableSpace CompactSet := by
  infer_instance


/-- Integral characterization of the weak topology used for areas. -/
theorem area_weak_iff (μ : ℕ → AreaMeasure) (ν : AreaMeasure) :
    Tendsto μ atTop (𝓝 ν) ↔ ∀ f : C(Sphere, ℝ),
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure Sphere)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure Sphere))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f
    exact h (BoundedContinuousFunction.mkOfCompact f)
  · intro h f
    exact h f.toContinuousMap


theorem continuous_distance_graph (D : C(Sphere × Sphere, ℝ≥0)) :
    ∃ K : DistanceGraph,
      (K : Set GraphPoint) = {p | p.height = D (p.first, p.second)} := by
  obtain ⟨e, he⟩ := graphPoint_product_homeomorph
  let g : Sphere × Sphere → GraphPoint := fun z => ⟨z.1, z.2, D z⟩
  have hg : Continuous g := by
    have h : g = fun z => e.symm (z.1, z.2, D z) := by
      funext z
      apply e.injective
      rw [e.apply_symm_apply]
      exact he _
    rw [h]
    exact e.symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk D.continuous))
  refine ⟨⟨⟨Set.range g, isCompact_range hg⟩, Set.range_nonempty g⟩, ?_⟩
  change Set.range g = _
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hp
    refine ⟨(p.first, p.second), ?_⟩
    change GraphPoint.mk p.first p.second (D (p.first, p.second)) = p
    rw [← hp]


/-- The full graph, with every pair of points retained. -/
def metricGraph (D : C(Sphere × Sphere, ℝ≥0)) : DistanceGraph :=
  (continuous_distance_graph D).choose

theorem metricGraph_coe (D : C(Sphere × Sphere, ℝ≥0)) :
    (metricGraph D : Set GraphPoint) = {p | p.height = D (p.first, p.second)} := by
  exact (continuous_distance_graph D).choose_spec


theorem metricGraph_continuous : Continuous metricGraph := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro D E
  simp only [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
  · intro p hp
    have hp' : p.height = D (p.first, p.second) := by
      simpa only [metricGraph_coe, Set.mem_setOf_eq] using hp
    refine ⟨⟨p.first, p.second, E (p.first, p.second)⟩, ?_, ?_⟩
    · rw [metricGraph_coe]
      rfl
    · change rho p.first p.first + rho p.second p.second +
        |(p.height : ℝ) - E (p.first, p.second)| ≤ dist D E
      rw [rho, IGBlueprint.Lib.CurveBorel.sdist_self, IGBlueprint.Lib.CurveBorel.sdist_self,
        zero_add, zero_add, hp']
      exact ContinuousMap.dist_apply_le_dist (f := D) (g := E) (p.first, p.second)
  · intro p hp
    have hp' : p.height = E (p.first, p.second) := by
      simpa only [metricGraph_coe, Set.mem_setOf_eq] using hp
    refine ⟨⟨p.first, p.second, D (p.first, p.second)⟩, ?_, ?_⟩
    · rw [metricGraph_coe]
      rfl
    · change rho p.first p.first + rho p.second p.second +
        |(p.height : ℝ) - D (p.first, p.second)| ≤ dist D E
      rw [rho, IGBlueprint.Lib.CurveBorel.sdist_self, IGBlueprint.Lib.CurveBorel.sdist_self,
        zero_add, zero_add, hp', abs_sub_comm]
      exact ContinuousMap.dist_apply_le_dist (f := D) (g := E) (p.first, p.second)


end CriticalFK.ST3
