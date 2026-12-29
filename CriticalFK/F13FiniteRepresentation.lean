import CriticalFK.ST4GHP
import Mathlib.Data.Fintype.BigOperators

/-! The degree measure and the scaled graph metric represent the finite maps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.F13

theorem sum_vertex_degrees {n : ℕ+} (M : ST1.PlanarMap n) :
    ∑ v, ST4.degree M v = 2 * (n : ℕ) := by
  have he : (∑ v, ST4.degree M v) =
      ∑ v, Fintype.card {d : ST1.Dart n | (ST1.vertexGraph M.val).connectedComponentMk d = v} := by
    apply Finset.sum_congr rfl
    intro v _
    exact Fintype.card_congr (Equiv.refl _)
  rw [he]
  rw [← Fintype.card_sigma]
  calc
    _ = Fintype.card (ST1.Dart n) := Fintype.card_congr
      (Equiv.sigmaFiberEquiv (ST1.vertexGraph M.val).connectedComponentMk)
    _ = _ := by simp [ST1.Dart, mul_comm]

theorem degreeMeasure_probability {n : ℕ+} (M : ST1.PlanarMap n) :
    IsProbabilityMeasure (ST4.degreeMeasure M) := by
  constructor
  simp only [ST4.degreeMeasure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.sum_div, ← Nat.cast_sum, sum_vertex_degrees]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact ENNReal.div_self (by positivity) (by finiteness)

@[instance_reducible]
def finiteGraphMetric {n : ℕ+} (M : ST1.PlanarMap n)
    (hc : (ST1.primalGraph M.val).Connected) (a : ℝ≥0) (ha : 0 < a) :
    MetricSpace (ST1.Vertex M.val) where
  dist u v := (a : ℝ) * ST1.graphDistance M.val u v
  dist_self u := by simp [ST1.graphDistance]
  dist_comm u v := by simp only [ST1.graphDistance, SimpleGraph.dist_comm]
  dist_triangle u v w := by
    dsimp [ST1.graphDistance]
    have h : ((ST1.primalGraph M.val).dist u w : ℝ) ≤
        (ST1.primalGraph M.val).dist u v + (ST1.primalGraph M.val).dist v w :=
      by exact_mod_cast hc.dist_triangle (u := u) (v := v) (w := w)
    simpa [mul_add] using mul_le_mul_of_nonneg_left h a.coe_nonneg
  eq_of_dist_eq_zero := by
    intro u v h
    have h0 : ST1.graphDistance M.val u v = 0 := by
      exact_mod_cast (mul_eq_zero.mp h).resolve_left (ne_of_gt (show (0 : ℝ) < a from ha))
    exact hc.dist_eq_zero_iff.mp h0

def finiteGraphSpace {n : ℕ+} (M : ST1.PlanarMap n)
    (hc : (ST1.primalGraph M.val).Connected) (a : ℝ≥0) (ha : 0 < a) : CompactMM.{0} := by
  letI := finiteGraphMetric M hc a ha
  exact {
    Carrier := ST1.Vertex M.val
    metric := inferInstance
    compact := inferInstance
    nonempty := inferInstance
    measure := @Measure.map (ST1.Vertex M.val) (ST1.Vertex M.val)
      (ST4.vertexMeasurable M.val) (borel _) id (ST4.degreeMeasure M)
    finite := by
      haveI := degreeMeasure_probability M
      infer_instance }

theorem finiteGraphSpace_represents {n : ℕ+} (M : ST1.PlanarMap n)
    (hc : (ST1.primalGraph M.val).Connected) (a : ℝ≥0) (ha : 0 < a) :
    ST4.RepresentsFinite M a (finiteGraphSpace M hc a ha) := by
  refine ⟨Equiv.refl _, fun _ _ => rfl, ?_, rfl⟩
  exact measurable_from_top

theorem finiteMM_represents {n : ℕ+} (M : ST1.PlanarMap n)
    (hc : (ST1.primalGraph M.val).Connected) (a : ℝ≥0) (ha : 0 < a) :
    ST4.RepresentsFinite M a (ST4.finiteMM M a) := by
  have h : ∃ X, ST4.RepresentsFinite M a X :=
    ⟨finiteGraphSpace M hc a ha, finiteGraphSpace_represents M hc a ha⟩
  simpa only [ST4.finiteMM, dite_eq_left h] using h.choose_spec

theorem representsFinite_probability {n : ℕ+} {M : ST1.PlanarMap n} {a : ℝ≥0}
    {X : CompactMM.{0}} (h : ST4.RepresentsFinite M a X) : IsProbabilityMeasure X.measure := by
  obtain ⟨e, _, _, hμ⟩ := h
  haveI := degreeMeasure_probability M
  rw [hμ]
  infer_instance

end CriticalFK.F13
