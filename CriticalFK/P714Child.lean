import CriticalFK.P714Weak
import CriticalFK.P714Core

/-! The core of a child, seen by one test: near areas and the vanishing half ring. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P714
open S48 P493 P492

/-- The first clause of `PlanCoreAccounting`. -/
abbrev WholeAccounting : Prop :=
  ∀ (D : S08.Filling) (H : Frame D),
    planCore H (wholePiece D) ≤ H.area ∧
    planCore H (wholePiece D) univ = ENNReal.ofReal (S03.diskVolume D.2 * areaUnit D.1) ∧
    H.area univ ≤ ENNReal.ofReal ((S03.diskVolume D.2 + D.1 : ℕ) * areaUnit D.1)

theorem unit_nonneg (k : ℕ) : 0 ≤ areaUnit k := by unfold areaUnit S03.v; positivity

theorem area_finite (hacc : WholeAccounting) {D : S08.Filling} (F : Frame D) :
    IsFiniteMeasure F.area := ⟨(hacc D F).2.2.trans_lt ENNReal.ofReal_lt_top⟩

theorem core_real (hacc : WholeAccounting) {D : S08.Filling} (F : Frame D) :
    (planCore F (wholePiece D)).real univ = S03.diskVolume D.2 * areaUnit D.1 := by
  rw [measureReal_def, (hacc D F).2.1,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (unit_nonneg _))]

theorem area_real_bounds (hacc : WholeAccounting) {D : S08.Filling} (F : Frame D) :
    S03.diskVolume D.2 * areaUnit D.1 ≤ F.area.real univ ∧
    F.area.real univ ≤ S03.diskVolume D.2 * areaUnit D.1 + D.1 * areaUnit D.1 := by
  have := area_finite hacc F
  have hU := unit_nonneg D.1
  constructor
  · rw [← core_real hacc F]
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((hacc D F).1 univ)
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hacc D F).2.2
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    push_cast at h
    rw [← add_mul]
    exact h

/-- The half ring changes a test by at most its bound times the mass of the ring. -/
theorem ring_error (hacc : WholeAccounting) {D : S08.Filling} (F : Frame D)
    {g : ST3.Sphere → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂planCore F (wholePiece D) - ∫ x, g x ∂F.area| ≤ C * (D.1 * areaUnit D.1) := by
  have := area_finite hacc F
  have hfin := planCore_finite F (wholePiece D)
  have hle := (hacc D F).1
  have he : F.area = (F.area - planCore F (wholePiece D)) + planCore F (wholePiece D) :=
    (Measure.sub_add_cancel_of_le hle).symm
  have hi (ρ : Measure ST3.Sphere) [IsFiniteMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have hint : ∫ x, g x ∂F.area = ∫ x, g x ∂(F.area - planCore F (wholePiece D)) +
      ∫ x, g x ∂planCore F (wholePiece D) := by
    conv_lhs => rw [he]
    exact integral_add_measure (hi _) (hi _)
  have hm : F.area.real univ = (F.area - planCore F (wholePiece D)).real univ +
      (planCore F (wholePiece D)).real univ := by
    conv_lhs => rw [he]
    exact measureReal_add_apply
  have hb := norm_integral_le_of_norm_le_const (μ := F.area - planCore F (wholePiece D))
    (f := g) (C := C) (Eventually.of_forall hC)
  rw [Real.norm_eq_abs] at hb
  rw [hint, sub_add_cancel_right, abs_neg]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have h1 := (area_real_bounds hacc F).2
  rw [core_real hacc F] at hm
  linarith

/-- One frame: near areas and near total mass control the test on the core. -/
theorem child_test (hacc : WholeAccounting) {y : LoopDisk} {D : S08.Filling} (F : Frame D)
    {g : ST3.Sphere → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C)
    {η δ : ℝ} (hδ : ∀ μ : Measure ST3.Sphere, IsFiniteMeasure μ →
      |μ.real univ - (y.area.map OnePoint.some).real univ| < δ →
      (∀ S, IsClosed S → μ S ≤ (y.area.map OnePoint.some) (Metric.thickening δ S) +
        ENNReal.ofReal δ) →
      |∫ x, g x ∂μ - ∫ x, g x ∂(y.area.map OnePoint.some)| < η)
    (hnear : AreaNear δ ∅ F y)
    (h1 : |S03.diskVolume D.2 * areaUnit D.1 - y.totalArea| < δ / 2)
    (h2 : D.1 * areaUnit D.1 < δ / 2) :
    |∫ x, g x ∂planCore F (wholePiece D) - ∫ x, g x ∂(y.area.map OnePoint.some)| ≤
      C * (D.1 * areaUnit D.1) + η := by
  have hν : (y.area.map (OnePoint.some : ℂ → ST3.Sphere)).real univ = y.totalArea := by
    rw [measureReal_def, Measure.map_apply OnePoint.continuous_coe.measurable MeasurableSet.univ,
      preimage_univ]
    rfl
  have hb := area_real_bounds hacc F
  have h3 := abs_lt.1 h1
  have ht := hδ F.area (area_finite hacc F)
    (by rw [hν, abs_lt]; constructor <;> linarith [hb.1, hb.2, h3.1, h3.2])
    (fun S hS => by
      simpa only [image_empty, Metric.thickening_empty, sdiff_empty] using hnear S hS)
  have hr := ring_error hacc F hg hC0 hC
  exact (abs_sub_le _ (∫ x, g x ∂F.area) _).trans (add_le_add hr ht.le)

#print axioms child_test
end CriticalFK.P714
