import MoT.S24N8AC
import MoT.S04L1

/-! P35: two half paths `z.1, z.2 ≥ 0` below a barrier `B`, as one path on the line; elementary facts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1

/-- The path `B - z.1` to the right and `B - z.2` to the left (when both halves have the same value at zero). -/
def depth (B : ℝ) (z : HalfPath × HalfPath) : C(ℝ, ℝ) :=
  ⟨fun x => B - (z.1 x.toNNReal + z.2 (-x).toNNReal - z.2 0), by fun_prop⟩

theorem depth_apply (B : ℝ) (z : HalfPath × HalfPath) (x : ℝ) :
    depth B z x = B - (z.1 x.toNNReal + z.2 (-x).toNNReal - z.2 0) := rfl

theorem continuous_depth2 : Continuous fun p : ℝ × (HalfPath × HalfPath) => depth p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : (ℝ × (HalfPath × HalfPath)) × ℝ =>
    p.1.1 - (p.1.2.1 p.2.toNNReal + p.1.2.2 (-p.2).toNNReal - p.1.2.2 0)
  fun_prop

theorem continuous_depth (B : ℝ) : Continuous (depth B) :=
  continuous_depth2.comp (continuous_const.prodMk continuous_id)

theorem measurable_depth (B : ℝ) : Measurable (depth B) := (continuous_depth B).measurable

theorem depth_right (B : ℝ) (z : HalfPath × HalfPath) {x : ℝ} (hx : 0 ≤ x) :
    depth B z x = B - z.1 x.toNNReal := by
  rw [depth_apply, Real.toNNReal_of_nonpos (neg_nonpos.2 hx)]; ring

theorem depth_left (B : ℝ) {z : HalfPath × HalfPath} (h : z.1 0 = z.2 0) {x : ℝ} (hx : x ≤ 0) :
    depth B z x = B - z.2 (-x).toNNReal := by
  rw [depth_apply, Real.toNNReal_of_nonpos hx, h]; ring

theorem depth_stop (B : ℝ) (z : HalfPath × HalfPath) {S : ℝ≥0} {x : ℝ} (hx : |x| ≤ S) :
    depth B (stopPath S z.1, stopPath S z.2) x = depth B z x := by
  have h1 : x.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ((le_abs_self x).trans hx)
  have h2 : (-x).toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ((neg_le_abs x).trans hx)
  simp only [depth_apply, stopPath, ContinuousMap.coe_mk, min_eq_left h1, min_eq_left h2, min_eq_left (zero_le (a := S))]

/-- The paths which stay below `B`. -/
def under (B : ℝ) : Set C(ℝ, ℝ) := {X | ∀ t, X t < B}

theorem mem_under_iff (B : ℝ) (X : C(ℝ, ℝ)) : X ∈ under B ↔
    (⟨fun t : ℝ≥0 => B - X t, by fun_prop⟩ : HalfPath) ∈ aliveInf ∧
      (⟨fun t : ℝ≥0 => B - X (-(t : ℝ)), by fun_prop⟩ : HalfPath) ∈ aliveInf := by
  constructor
  · exact fun h => ⟨fun t => sub_pos.2 (h _), fun t => sub_pos.2 (h _)⟩
  · rintro ⟨h1, h2⟩ t
    rcases le_total 0 t with ht | ht
    · have := h1 ⟨t, ht⟩
      exact sub_pos.1 this
    · have := h2 ⟨-t, neg_nonneg.2 ht⟩
      have h3 : 0 < B - X (-(-t)) := this
      rw [neg_neg] at h3
      exact sub_pos.1 h3

theorem measurableSet_under (B : ℝ) : MeasurableSet (under B) := by
  have h1 : Measurable fun X : C(ℝ, ℝ) => (⟨fun t : ℝ≥0 => B - X t, by fun_prop⟩ : HalfPath) :=
    ContinuousMap.measurable_iff_eval.2 fun t => ((continuous_eval_const (t : ℝ)).measurable).const_sub B
  have h2 : Measurable fun X : C(ℝ, ℝ) => (⟨fun t : ℝ≥0 => B - X (-(t : ℝ)), by fun_prop⟩ : HalfPath) :=
    ContinuousMap.measurable_iff_eval.2 fun t => ((continuous_eval_const (-(t : ℝ))).measurable).const_sub B
  have : under B = {X | (⟨fun t : ℝ≥0 => B - X t, by fun_prop⟩ : HalfPath) ∈ aliveInf} ∩
      {X | (⟨fun t : ℝ≥0 => B - X (-(t : ℝ)), by fun_prop⟩ : HalfPath) ∈ aliveInf} := by
    ext X; exact mem_under_iff B X
  rw [this]
  exact (h1 measurableSet_aliveInf).inter (h2 measurableSet_aliveInf)

theorem depth_mem_under (B : ℝ) {z : HalfPath × HalfPath} (h : z.1 0 = z.2 0) :
    depth B z ∈ under B ↔ z.1 ∈ aliveInf ∧ z.2 ∈ aliveInf := by
  constructor
  · intro hz
    constructor
    · intro t
      have := hz t
      rw [depth_right B z (NNReal.coe_nonneg t), Real.toNNReal_coe] at this
      linarith
    · intro t
      have := hz (-(t : ℝ))
      rw [depth_left B h (neg_nonpos.2 (NNReal.coe_nonneg t)), neg_neg, Real.toNNReal_coe] at this
      linarith
  · rintro ⟨h1, h2⟩ x
    rcases le_total 0 x with hx | hx
    · rw [depth_right B z hx]; have := h1 x.toNNReal; linarith
    · rw [depth_left B h hx]; have := h2 (-x).toNNReal; linarith

/-- For all starting points but one the path `y + w` is either positive on `[0,S]` or strictly negative somewhere there. -/
theorem exists_level (S : ℝ≥0) (w : HalfPath) : ∃ y₀ : ℝ, ∀ y : ℝ, y ≠ y₀ →
    (∃ ε > 0, ∀ t ≤ S, ε ≤ y + w t) ∨ ∃ t ≤ S, y + w t < 0 := by
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_isMinOn
    ⟨0, le_rfl, zero_le⟩ w.continuous.continuousOn
  refine ⟨-w t₀, fun y hy => ?_⟩
  rcases lt_or_gt_of_ne hy with h | h
  · exact Or.inr ⟨t₀, ht₀.2, by linarith⟩
  · exact Or.inl ⟨y + w t₀, by linarith, fun t ht => by have := hmin ⟨zero_le, ht⟩; change w t₀ ≤ w t at this; linarith⟩

theorem ae_level (S : ℝ≥0) (w : HalfPath) : ∀ᵐ y : ℝ,
    (∃ ε > 0, ∀ t ≤ S, ε ≤ y + w t) ∨ ∃ t ≤ S, y + w t < 0 := by
  obtain ⟨y₀, h⟩ := exists_level S w
  filter_upwards [Measure.ae_ne volume y₀] with y hy using h y hy

end CriticalFK.P35
