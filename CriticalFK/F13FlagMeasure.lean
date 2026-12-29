import CriticalFK.F13FiniteRepresentation
import CriticalFK.P84Triangle

/-! Uniform area on the disjoint flags, and its degree-weighted corner marginal. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.F13

def disjointFlagArea (n : ℕ+) : Measure (ST1.Flag n × ST1.Triangle) :=
  (4 * (n : ℝ≥0∞))⁻¹ • ∑ t : ST1.Flag n,
    ST1.triangleArea.map (fun p => (t, p))

theorem disjointFlagArea_map {n : ℕ+} {Y : Type*} [MeasurableSpace Y]
    (f : ST1.Flag n × ST1.Triangle → Y) (hf : Measurable f) :
    (disjointFlagArea n).map f = (4 * (n : ℝ≥0∞))⁻¹ •
      ∑ t : ST1.Flag n, ST1.triangleArea.map (fun p => f (t, p)) := by
  rw [disjointFlagArea, Measure.map_smul _ hf.aemeasurable,
    Measure.map_finset_sum' hf.aemeasurable]
  congr 1
  exact Finset.sum_congr rfl fun t _ => Measure.map_map hf measurable_prodMk_left

theorem inclusion_continuous {n : ℕ+} (σ : ST1.Rotation n) (t : ST1.Flag n) :
    Continuous (ST1.flagInclusion σ t) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem disjointFlagArea_quotient {n : ℕ+} (σ : ST1.Rotation n) :
    (disjointFlagArea n).map (fun q => ST1.flagInclusion σ q.1 q.2) = ST1.area σ :=
  disjointFlagArea_map _ continuous_quotient_mk'.measurable

theorem sum_dart_vertices {n : ℕ+} (M : ST1.PlanarMap n)
    {A : Type*} [AddCommMonoid A] (f : ST1.Vertex M.val → A) :
    (∑ d : ST1.Dart n, f ((ST1.vertexGraph M.val).connectedComponentMk d)) =
      ∑ v : ST1.Vertex M.val, ST4.degree M v • f v := by
  rw [← Fintype.sum_fiberwise' (ST1.vertexGraph M.val).connectedComponentMk]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_const, Finset.card_univ]
  congr 1
  exact Fintype.card_congr (Equiv.refl _)

theorem flag_corner_measure {n : ℕ+} (M : ST1.PlanarMap n) :
    (4 * (n : ℝ≥0∞))⁻¹ •
      (∑ t : ST1.Flag n, Measure.dirac ((ST1.vertexGraph M.val).connectedComponentMk t.1)) =
        ST4.degreeMeasure M := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib, sum_dart_vertices, ← two_nsmul,
    Finset.smul_sum, Finset.smul_sum]
  unfold ST4.degreeMeasure
  apply Finset.sum_congr rfl
  intro v _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, smul_smul]
  congr 1
  have hn : (n : ℝ≥0∞) ≠ 0 := by positivity
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := by finiteness
  simp only [Nat.cast_ofNat, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr hnt) (Or.inr hn)]
  have h42 : (4 : ℝ≥0∞)⁻¹ * 2 = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  calc
    (4 : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ * 2 * (ST4.degree M v : ℝ≥0∞) =
        (ST4.degree M v : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * ((4 : ℝ≥0∞)⁻¹ * 2) := by ring
    _ = _ := by rw [h42]; ring

theorem disjointFlagArea_vertices {n : ℕ+} (M : ST1.PlanarMap n) :
    (disjointFlagArea n).map (fun q =>
      (ST1.vertexGraph M.val).connectedComponentMk q.1.1) = ST4.degreeMeasure M := by
  rw [disjointFlagArea_map (fun q : ST1.Flag n × ST1.Triangle =>
    (ST1.vertexGraph M.val).connectedComponentMk q.1.1)
      ((show Measurable (fun t : ST1.Flag n =>
        (ST1.vertexGraph M.val).connectedComponentMk t.1) from measurable_of_finite _).comp
          measurable_fst)]
  simp only [Measure.map_const, measure_univ, one_smul]
  exact flag_corner_measure M

end CriticalFK.F13
