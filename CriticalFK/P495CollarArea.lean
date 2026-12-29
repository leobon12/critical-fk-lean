import CriticalFK.P495CollarRegions
import CriticalFK.P495ChartArea

/-! P495: the collar area bound, with the ring error in disk units. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 ST3

theorem areaUnit_nonneg (k : ℕ) : 0 ≤ areaUnit k := by
  unfold areaUnit S03.v
  positivity

theorem closedDisc_closed : IsClosed closedDisc :=
  (isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe |>.isClosed

theorem collar_area_bound {x : FiniteMarked} {c : P191.CutCode} {e} {side : Bool}
    {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ Sphere}
    {η : SourceLoop x.1 → ParametrizedLoop} (hc : Collar x c e side F G η)
    {y : LoopDisk} {δ : ℝ} (hδ : 0 < δ) (hf : FlagsNear δ ∅ F) (ha : AreaNear δ ∅ F y)
    (A : Set Sphere) (hA : IsClosed A) :
    ENNReal.ofReal (2 * (x.1.1 : ℕ) * areaUnit (codeDisk c side).1) * placedArea x.1 G (A ∩ closedDisc) ≤
      (y.area.map OnePoint.some) (Metric.thickening (2 * δ) A) + ENNReal.ofReal δ +
        ENNReal.ofReal (((c.1.1 + c.1.2 : ℕ) : ℝ) * areaUnit (codeDisk c side).1) := by
  let T := flagStar F A ∩ closedDisc
  have hT : IsClosed T := (flagStar_closed F A).inter closedDisc_closed
  have hmul (a : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal (a * areaUnit (codeDisk c side).1) =
      ENNReal.ofReal (areaUnit (codeDisk c side).1) * ENNReal.ofReal a := by
    rw [ENNReal.ofReal_mul ha, mul_comm]
  have hframe : ENNReal.ofReal (areaUnit (codeDisk c side).1) *
      (ENNReal.ofReal (2 * ((capSample F.cap).1 : ℕ)) * placedArea (capSample F.cap) F.place T) =
      F.area T := by
    rw [Frame.area, Measure.restrict_apply hT.measurableSet, Measure.smul_apply,
      hmul _ (by positivity)]
    have he : T ∩ closedDisc = T := inter_eq_left.mpr inter_subset_right
    rw [he]
    simp only [smul_eq_mul]
    ring
  have hh := mul_le_mul_right (hc.2.2.2.2.2.2 A hA.measurableSet)
    (ENNReal.ofReal (areaUnit (codeDisk c side).1))
  rw [mul_add, hframe] at hh
  have hb := ha T hT
  simp only [image_empty, Metric.thickening_empty, diff_empty] at hb
  have hi : Metric.thickening δ T ⊆ Metric.thickening (2 * δ) A := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
    obtain ⟨v, hv, hwv⟩ := Metric.mem_thickening_iff.mp (flagStar_subset F hf A hw)
    exact Metric.mem_thickening_iff.mpr ⟨v, hv, (dist_triangle _ _ _).trans_lt (by linarith)⟩
  have hb' := hb.trans (add_le_add (measure_mono hi) le_rfl)
  have hh' := hh.trans (add_le_add hb' le_rfl)
  rw [hmul _ (by positivity), hmul _ (by positivity)]
  simpa only [mul_assoc] using hh'

theorem collar_chart_area_bound {r : S08.CutRecord} (hr : RecordGood r) (side : Bool)
    (H : Sphere ≃ₜ Sphere)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = S08.closureExtension (r.2.2.1 side) z)
    {S : Set Sphere} (hS : H '' closedDisc = S)
    (hsub : S08.sideDomain r.1.2.2.1 (recordSide r side) ⊆ S)
    {x : FiniteMarked} {c : P191.CutCode} {e} {F : Frame (codeDisk c side)}
    {G : Source x.1 ≃ₜ Sphere} {η : SourceLoop x.1 → ParametrizedLoop}
    (hc : Collar x c e side F G η) {u δ ε : ℝ} (hδ : 0 < δ)
    (hf : FlagsNear δ ∅ F) (ha : AreaNear δ ∅ F (sideDisk (recordPair r) side u))
    (hm : ∀ v w : Sphere, dist v w < 2 * δ → dist (H v) (H w) < ε)
    (A : Set Sphere) (hA : IsClosed A) :
    ENNReal.ofReal (2 * (x.1.1 : ℕ) * areaUnit (codeDisk c side).1) *
        placedArea x.1 (G.trans H) (A ∩ S) ≤
      ENNReal.ofReal (r.2.1.1.1 ^ 2)⁻¹ *
        (r.1.1.2 : Measure Sphere) (Metric.thickening ε A ∩ S) + ENNReal.ofReal δ +
        ENNReal.ofReal (((c.1.1 + c.1.2 : ℕ) : ℝ) * areaUnit (codeDisk c side).1) := by
  have hSc : IsClosed S := hS ▸ (closedDisc_closed.isCompact.image H.continuous).isClosed
  have hp : H ⁻¹' S = closedDisc := by rw [← hS, H.injective.preimage_image]
  have hplaced : placedArea x.1 (G.trans H) (A ∩ S) = placedArea x.1 G (H ⁻¹' A ∩ closedDisc) := by
    unfold placedArea
    change (ST1.area _).map (H ∘ G) (A ∩ S) = _
    rw [← Measure.map_map H.continuous.measurable G.continuous.measurable,
      Measure.map_apply H.continuous.measurable (hA.inter hSc).measurableSet, preimage_inter, hp]
  rw [hplaced]
  apply (collar_area_bound hc hδ hf ha (H ⁻¹' A) (hA.preimage H.continuous)).trans
  apply add_le_add_left
  apply add_le_add_left
  have hi : Metric.thickening (2 * δ) (H ⁻¹' A) ⊆ H ⁻¹' Metric.thickening ε A := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
    exact Metric.mem_thickening_iff.mpr ⟨H w, hw, hm _ _ hzw⟩
  apply (measure_mono hi).trans
  rw [← Measure.map_apply H.continuous.measurable Metric.isOpen_thickening.measurableSet,
    record_chart_area hr side H he u, Measure.smul_apply,
    Measure.restrict_apply Metric.isOpen_thickening.measurableSet]
  exact mul_le_mul_right (measure_mono (inter_subset_inter_right _ hsub)) _

#print axioms collar_area_bound
#print axioms collar_chart_area_bound
end CriticalFK.P495
