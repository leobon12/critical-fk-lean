import CriticalFK.P324Var
import CriticalFK.S15StatementsAdapters
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

/-! P324: for a Lipschitz clock the arclength measure (with multiplicity) is the image of `‖f'‖ dt`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P324
open CriticalFK.S15 CriticalFK.P30

variable {f : ℝ → ℂ} {K : ℝ≥0}

/-- The image of `‖f'‖ dt` on `[0,1]`. -/
def speedMeasure (f : ℝ → ℂ) : Measure ℂ :=
  ((volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t => ‖deriv f t‖ₑ).map f

theorem speed_apply (hf : LipschitzWith K f) {B : Set ℂ} (hB : MeasurableSet B) :
    speedMeasure f B = ∫⁻ t in f ⁻¹' B ∩ Icc 0 1, ‖deriv f t‖ₑ := by
  have hm := hf.continuous.measurable hB
  rw [speedMeasure, Measure.map_apply hf.continuous.measurable hB, withDensity_apply _ hm, Measure.restrict_restrict hm]

theorem speed_univ (hf : LipschitzWith K f) : speedMeasure f univ = ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv f t‖ₑ := by
  rw [speed_apply hf MeasurableSet.univ, preimage_univ, univ_inter]

theorem speed_finite (hf : LipschitzWith K f) : IsFiniteMeasure (speedMeasure f) := by
  refine ⟨?_⟩
  rw [speed_univ hf]
  refine (lintegral_mono (g := fun _ => (K : ℝ≥0∞)) fun t => ?_).trans_lt ?_
  · exact enorm_le_coe.2 (norm_deriv_le_of_lipschitz hf)
  · simp

theorem arcOn_closed_le (hf : LipschitzWith K f) (γ : Curve ℂ) (hγ : ∀ t : Time, γ t = f t) {F : Set ℂ}
    (hF : MeasurableSet F) {δ a b : ℝ} (hd : K * (b - a) ≤ δ) :
    arcOn γ a b F ≤ ∫⁻ t in Ico a b, (f ⁻¹' Metric.cthickening δ F ∩ Icc 0 1).indicator (fun t => ‖deriv f t‖ₑ) t := by
  by_cases h : ∃ s ∈ cell a b, γ s ∈ F
  · obtain ⟨s, hs, hsF⟩ := h
    refine (measure_mono (subset_univ F)).trans ?_
    rw [arcOn_univ_eq]
    refine (variation_cell_le hf γ hγ a b).trans ?_
    have hm : MeasurableSet (f ⁻¹' Metric.cthickening δ F ∩ Icc 0 1) :=
      (hf.continuous.measurable Metric.isClosed_cthickening.measurableSet).inter measurableSet_Icc
    rw [setLIntegral_indicator hm, inter_assoc]
    refine lintegral_mono_set ?_
    rintro t ⟨ht, ht1⟩
    refine ⟨?_, ht1, ht⟩
    rw [hγ] at hsF
    refine Metric.mem_cthickening_of_dist_le (f t) (f s) δ F hsF ?_
    refine (hf.dist_le_mul t s).trans (le_trans ?_ hd)
    refine mul_le_mul_of_nonneg_left ?_ K.2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · have h0 : arcOn γ a b F = 0 := by
      rw [arcOn, withDensity_apply _ hF, setLIntegral_congr_fun (g := fun _ => 0) hF, lintegral_zero]
      intro x hx
      have : cell a b ∩ γ ⁻¹' {x} = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨h1, rfl⟩; exact h ⟨s, h1, hx⟩
      simp [multOn, this]
    rw [h0]; exact zero_le

theorem arc_thick_le (hf : LipschitzWith K f) (γ : Curve ℂ) (hγ : ∀ t : Time, γ t = f t) {F : Set ℂ}
    (hF : MeasurableSet F) {δ : ℝ} (hδ : 0 < δ) : arcMeasure γ F ≤ speedMeasure f (Metric.cthickening δ F) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (K / δ)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hs : (K : ℝ) * (1 / m) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ hm0]
    rw [div_lt_iff₀ hδ] at hm; linarith
  set G : ℝ → ℝ≥0∞ := (f ⁻¹' Metric.cthickening δ F ∩ Icc 0 1).indicator (fun t => ‖deriv f t‖ₑ) with hG
  have key : ∀ N : ℕ, arcOn γ 0 (N / m) F ≤ ∫⁻ t in Ico (0 : ℝ) (N / m), G t := by
    intro N
    induction N with
    | zero =>
      have h := arcOn_closed_le hf γ hγ hF (δ := δ) (a := 0) (b := 0) (by simpa using hδ.le)
      simpa using h
    | succ N ih =>
      have h1 : (0 : ℝ) ≤ N / m := by positivity
      have h2 : (N : ℝ) / m ≤ ((N + 1 : ℕ) : ℝ) / m := by
        push_cast; exact div_le_div_of_nonneg_right (by linarith) hm0.le
      rw [arcOn_add γ h1 h2, Measure.add_apply, ← Ico_union_Ico_eq_Ico h1 h2,
        lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]
      refine add_le_add ih (arcOn_closed_le hf γ hγ hF ?_)
      refine le_trans (le_of_eq ?_) hs
      push_cast; ring
  have hc : arcMeasure γ = arcOn γ 0 ((2 * m : ℕ) / m) := by
    rw [← arcOn_full]; congr 1; push_cast; field_simp
  have hM : MeasurableSet (f ⁻¹' Metric.cthickening δ F ∩ Icc 0 1) :=
    (hf.continuous.measurable Metric.isClosed_cthickening.measurableSet).inter measurableSet_Icc
  rw [hc, speed_apply hf Metric.isClosed_cthickening.measurableSet]
  refine (key _).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [hG, lintegral_indicator hM]

/-- **The arclength measure of a Lipschitz curve is the image of `‖f'‖ dt`.** -/
theorem arcMeasure_eq (hf : LipschitzWith K f) (γ : Curve ℂ) (hγ : ∀ t : Time, γ t = f t) :
    arcMeasure γ = speedMeasure f := by
  have hfin := speed_finite hf
  have hclosed : ∀ F : Set ℂ, IsClosed F → arcMeasure γ F ≤ speedMeasure f F := by
    intro F hF
    have ht : Tendsto (fun δ => speedMeasure f (Metric.cthickening δ F)) (𝓝[>] 0) (𝓝 (speedMeasure f F)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact arc_thick_le hf γ hγ hF.measurableSet hδ
  have hfa : IsFiniteMeasure (arcMeasure γ) :=
    ⟨(hclosed univ isClosed_univ).trans_lt (measure_lt_top _ _)⟩
  have hle : arcMeasure γ ≤ speedMeasure f := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [hB.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    exact iSup₂_le fun F hFB => iSup_le fun hF => (hclosed F hF).trans (measure_mono hFB)
  have huniv : speedMeasure f univ ≤ arcMeasure γ univ := by
    rw [speed_univ hf, arcMeasure_univ_eq]
    refine (speed_le hf).trans (le_of_eq ?_)
    have h1 := eVariationOn.comp_eq_of_monotoneOn f (t := (univ : Set Time)) (fun t : Time => (t : ℝ))
      (fun _ _ _ _ h => h)
    rw [image_univ, Subtype.range_coe] at h1
    rw [← h1]; congr 1; funext t; exact (hγ t).symm
  exact Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle univ) huniv)

theorem D8_1_derivative_bridge_of : CriticalFK.S15.D8_1_derivative_bridge := by
  intro f K hf ρ hρ
  rw [lineIntegral, arcMeasure_eq hf _ fun _ => rfl, speedMeasure, lintegral_map hρ hf.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_deriv f).enorm
      (show Measurable fun t => ρ (f t) from hρ.comp hf.continuous.measurable)]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm, ofReal_norm]

end CriticalFK.P324
