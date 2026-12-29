import CriticalFK.F13Metric
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- Countable codes for nonempty finite rational metric spaces with rational
nonnegative weights. Zero weights are retained as points of the space. -/
def RationalData (n : ℕ) :=
  {p : (Fin (n + 1) → Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) //
    (∀ x, p.1 x x = 0) ∧ (∀ x y, p.1 x y = p.1 y x) ∧
    (∀ x y z, p.1 x z ≤ p.1 x y + p.1 y z) ∧
    (∀ x y, p.1 x y = 0 → x = y) ∧ (∀ x y, 0 ≤ p.1 x y) ∧ ∀ x, 0 ≤ p.2 x}

instance (n : ℕ) : Countable (RationalData n) := inferInstanceAs (Countable (Subtype _))

def RationalData.metric {n : ℕ} (q : RationalData n) : MetricSpace (Fin (n + 1)) where
  dist x y := q.val.1 x y
  dist_self x := by exact_mod_cast q.property.1 x
  dist_comm x y := by exact_mod_cast q.property.2.1 x y
  dist_triangle x y z := by exact_mod_cast q.property.2.2.1 x y z
  eq_of_dist_eq_zero h := q.property.2.2.2.1 _ _ (by exact_mod_cast h)

noncomputable def RationalData.space {n : ℕ} (q : RationalData n) : CompactMM.{0} := by
  letI := q.metric
  letI : TopologicalSpace (Fin (n + 1)) := q.metric.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (Fin (n + 1)) := borel _
  exact ⟨Fin (n + 1), q.metric, inferInstance, inferInstance,
    ∑ x, Real.toNNReal (q.val.2 x) • Measure.dirac x, inferInstance⟩

instance RationalData.fintype {n : ℕ} (q : RationalData n) : Fintype q.space := by
  change Fintype (Fin (n + 1))
  infer_instance

/-- Upward rounding preserves the triangle inequality. -/
noncomputable def roundRat (c : ℚ) (x : ℝ) : ℚ := (⌈x / (c : ℝ)⌉ : ℚ) * c

theorem roundRat_bounds {c : ℚ} (hc : 0 < c) (x : ℝ) :
    x ≤ (roundRat c x : ℝ) ∧ (roundRat c x : ℝ) < x + (c : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ := mul_le_mul_of_nonneg_right (Int.le_ceil (x / (c : ℝ))) hc'.le
  have h₂ := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x / (c : ℝ))) hc'
  constructor
  · simpa [roundRat, div_mul_cancel₀ _ hc'.ne', Rat.cast_mul] using h₁
  · simpa [roundRat, add_mul, div_mul_cancel₀ _ hc'.ne', Rat.cast_mul] using h₂

theorem roundRat_triangle {c : ℚ} (hc : 0 < c) {x y z : ℝ} (h : x ≤ y + z) :
    roundRat c x ≤ roundRat c y + roundRat c z := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have ht := (Int.ceil_mono (div_le_div_of_nonneg_right h hc'.le)).trans
    (by simpa [add_div] using Int.ceil_add_le (y / (c : ℝ)) (z / (c : ℝ)))
  have ht' : (⌈x / (c : ℝ)⌉ : ℚ) ≤ ⌈y / (c : ℝ)⌉ + ⌈z / (c : ℝ)⌉ := by exact_mod_cast ht
  simpa [roundRat, add_mul] using mul_le_mul_of_nonneg_right ht' hc.le

noncomputable def roundedData {n : ℕ} (X : CompactMM.{0}) (e : Fin (n + 1) ≃ X)
    (c : ℚ) (hc : 0 < c) : RationalData n := by
  refine ⟨(fun x y => roundRat c (dist (e x) (e y)),
    fun x => roundRat c (X.measure {e x}).toReal), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [roundRat]
  · intro x y
    dsimp only [Prod.fst]
    rw [dist_comm]
  · intro x y z
    exact roundRat_triangle hc (dist_triangle _ _ _)
  · intro x y h
    apply e.injective
    apply dist_eq_zero.mp
    dsimp only [Prod.fst] at h
    have hb := (roundRat_bounds hc (dist (e x) (e y))).1
    rw [h, Rat.cast_zero] at hb
    exact le_antisymm hb dist_nonneg
  · intro x y
    exact_mod_cast dist_nonneg.trans (roundRat_bounds hc (dist (e x) (e y))).1
  · intro x
    exact_mod_cast ENNReal.toReal_nonneg.trans (roundRat_bounds hc (X.measure {e x}).toReal).1

end CriticalFK.F13
