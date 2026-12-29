import CriticalFK.P38RadiusContraction

/-! A power bound for unusually small point cells. The constants are uniform
over the root, its constant boundary value, and its marked interior point. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

theorem root_radius_ratio_tail (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {z : ℂ} (hz : z ∈ points U)
    (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 64) :
    (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z
      (δ * conformalRadius U z)} ≤
      ENNReal.ofReal (2 * Real.exp (P202.upC / (2 * (2 * heightGap) ^ 2)) *
        Real.exp (-(Real.log (1 / (64 * δ)) / (128 * (2 * heightGap) ^ 2)))) := by
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  let P := (gffLaw U (fun _ => c)).map (fun k => (k, rootLayer U c k))
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
    (rootLayer_map h.1 hU c).2
  have : IsProbabilityMeasure P := hP.1
  have ht := coupling_radius_ratio_tail hU hg (le_of_eq (abs_of_pos hg))
    (le_of_eq (abs_of_pos hg)) hP hz hδ hδ'
  have hm : MeasurableSet {x : Fld U × Layer | SmallPointCell U x.2 z
      (δ * conformalRadius U z)} :=
    (measurable_const.prodMk measurable_snd)
      (measurableSet_smallPointCell z (δ * conformalRadius U z))
  have he : P {x | SmallPointCell U x.2 z (δ * conformalRadius U z)} =
      (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z
        (δ * conformalRadius U z)} :=
    Measure.map_apply (measurable_id.prodMk (measurable_rootLayer h.1 U c)) hm
  rw [← he]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ht

theorem exists_root_radius_power_tail (h : S43.U6_1a) :
    ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ U : Window, S43.BoundedDisk U → ∀ z ∈ points U, ∀ c δ : ℝ,
        0 < δ → δ < 1 / 64 →
        (gffLaw U (fun _ => c)) {k | SmallPointCell U (rootLayer U c k) z
          (δ * conformalRadius U z)} ≤ ENNReal.ofReal (C * δ ^ α) := by
  let m : ℝ := 2 * heightGap
  have hm : 0 < m := by dsimp [m, heightGap]; positivity
  let α : ℝ := (128 * m ^ 2)⁻¹
  let C : ℝ := 2 * Real.exp (P202.upC / (2 * m ^ 2)) * (64 : ℝ) ^ α
  have hα : 0 < α := by dsimp [α]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, α, hα, ?_⟩
  intro U hU z hz c δ hδ hδ'
  have he : Real.exp (-(Real.log (1 / (64 * δ)) / (128 * m ^ 2))) =
      (64 * δ) ^ α := by
    rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv]
    congr 1
    dsimp [α]
    ring
  have ht := root_radius_ratio_tail h hU hz c hδ hδ'
  change _ ≤ ENNReal.ofReal (2 * Real.exp (P202.upC / (2 * m ^ 2)) *
    Real.exp (-(Real.log (1 / (64 * δ)) / (128 * m ^ 2)))) at ht
  rw [he, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hδ.le] at ht
  simpa only [C, mul_assoc] using ht

#print axioms exists_root_radius_power_tail

end CriticalFK.P38
