import IGBlueprint.Lib.N74_1CollarBase
import QLE.StatementCheckCLine
import Mathlib.Topology.Piecewise

/-! Injective Schwarz reflection across a complete circular seam. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint.Lib.N74_1Collar (rf norm_rf rf_rf rf_of_norm_one
  continuousAt_rf differentiableAt_rf_comp)

namespace CriticalFK.F01

def circleReflectExtension (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 1 ≤ ‖z‖ then f z else rf (f (rf z))

theorem circleReflectExtension_outer (f : ℂ → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    circleReflectExtension f z = f z := by simp [circleReflectExtension, hz]

theorem circleReflectExtension_inner (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    circleReflectExtension f z = rf (f (rf z)) := by
  simp [circleReflectExtension, hz.not_ge]

section
variable {U : Set ℂ} (hU : IsOpen U) (h0 : ∀ z ∈ U, z ≠ 0)
  (hUrf : MapsTo rf U U) {f : ℂ → ℂ}
  (hc : ContinuousOn f (U ∩ {z | 1 ≤ ‖z‖}))
  (hb : ∀ z ∈ U, ‖z‖ = 1 → ‖f z‖ = 1)
  (hs : ∀ z ∈ U, 1 < ‖z‖ → 0 < ‖f z‖ ∧ ‖f z‖ < 1)

include h0 hUrf hb hs in
theorem circleReflectExtension_norm {z : ℂ} (hz : z ∈ U) :
    (‖z‖ < 1 → 1 < ‖circleReflectExtension f z‖) ∧
    (‖z‖ = 1 → ‖circleReflectExtension f z‖ = 1) ∧
    (1 < ‖z‖ → ‖circleReflectExtension f z‖ < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (h0 z hz)
    have hr : 1 < ‖rf z‖ := by rw [norm_rf]; exact one_lt_inv₀ hz0 |>.mpr hi
    obtain ⟨hpos, hlt⟩ := hs (rf z) (hUrf hz) hr
    rw [circleReflectExtension_inner f hi, norm_rf]
    exact (one_lt_inv₀ hpos).mpr hlt
  · intro he
    rw [circleReflectExtension_outer f he.ge]
    exact hb z hz he
  · intro ho
    rw [circleReflectExtension_outer f ho.le]
    exact (hs z hz ho).2

include h0 hUrf hc hb hs in
theorem circleReflectExtension_continuous : ContinuousOn (circleReflectExtension f) U := by
  have houter : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hinner : closure {z : ℂ | ¬1 ≤ ‖z‖} ⊆ {z : ℂ | ‖z‖ ≤ 1} := by
    apply closure_minimal
    · intro z hz; exact (lt_of_not_ge hz).le
    · exact isClosed_le continuous_norm continuous_const
  have hrfmem {z : ℂ} (hz : z ∈ U) (hi : ‖z‖ ≤ 1) :
      rf z ∈ U ∩ {z | 1 ≤ ‖z‖} := by
    refine ⟨hUrf hz, ?_⟩
    rw [mem_setOf, norm_rf]
    exact (one_le_inv₀ (norm_pos_iff.mpr (h0 z hz))).mpr hi
  have hrfval {z : ℂ} (hz : z ∈ U) (hi : ‖z‖ ≤ 1) : f (rf z) ≠ 0 := by
    have hr := hrfmem hz hi
    rcases (show 1 ≤ ‖rf z‖ from hr.2).eq_or_lt with he | hl
    · apply norm_ne_zero_iff.mp
      rw [hb (rf z) hr.1 he.symm]
      exact one_ne_zero
    · exact norm_pos_iff.mp (hs (rf z) hr.1 hl).1
  unfold circleReflectExtension
  apply ContinuousOn.if
  · intro z hz
    have hz1 : ‖z‖ = 1 := (frontier_le_subset_eq continuous_const continuous_norm hz.2).symm
    rw [rf_of_norm_one hz1, rf_of_norm_one (hb z hz.1 hz1)]
  · simpa only [houter.closure_eq] using hc
  · intro z hz
    have hz1 := hinner hz.2
    have hrc : ContinuousWithinAt rf (U ∩ closure {z : ℂ | ¬1 ≤ ‖z‖}) z :=
      (continuousAt_rf (h0 z hz.1)).continuousWithinAt
    have hfc : ContinuousWithinAt (fun w => f (rf w))
        (U ∩ closure {z : ℂ | ¬1 ≤ ‖z‖}) z :=
      (hc _ (hrfmem hz.1 hz1)).comp hrc (fun w hw => hrfmem hw.1 (hinner hw.2))
    exact (continuousAt_rf (hrfval hz.1 hz1)).comp_continuousWithinAt
      (f := fun w => f (rf w)) hfc

include hU h0 hUrf hc hb hs in
theorem circleReflectExtension_differentiable
    (hd : DifferentiableOn ℂ f (U ∩ {z | 1 < ‖z‖})) :
    DifferentiableOn ℂ (circleReflectExtension f) U := by
  have hcont := circleReflectExtension_continuous h0 hUrf hc hb hs
  apply QLE.StatementC.Check.holomorphic_across_circle hU hcont
  intro z hz
  have hne : ‖z‖ ≠ 1 := by simpa only [mem_sphere_zero_iff_norm] using hz.2
  have hO : IsOpen (U ∩ {z : ℂ | 1 < ‖z‖}) :=
    hU.inter (isOpen_lt continuous_const continuous_norm)
  rcases lt_or_gt_of_ne hne with hi | ho
  · have hr : 1 < ‖rf z‖ := by
      rw [norm_rf]
      exact (one_lt_inv₀ (norm_pos_iff.mpr (h0 z hz.1))).mpr hi
    have hrf := hUrf hz.1
    have hdf := hd.differentiableAt (hO.mem_nhds ⟨hrf, hr⟩)
    have hdn := norm_pos_iff.mp (hs (rf z) hrf hr).1
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_rf_comp (h0 z hz.1) hdf hdn).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hi] with w hw
    exact circleReflectExtension_inner f hw
  · apply DifferentiableAt.differentiableWithinAt
    apply (hd.differentiableAt (hO.mem_nhds ⟨hz.1, ho⟩)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds ho] with w hw
    exact circleReflectExtension_outer f hw.le

include h0 hUrf hb hs in
theorem circleReflectExtension_injOn (hi : InjOn f (U ∩ {z | 1 ≤ ‖z‖})) :
    InjOn (circleReflectExtension f) U := by
  have hsep {z : ℂ} (hz : z ∈ U) (ho : 1 ≤ ‖z‖) :
      ‖circleReflectExtension f z‖ ≤ 1 := by
    rcases ho.eq_or_lt with he | hl
    · exact (circleReflectExtension_norm h0 hUrf hb hs hz).2.1 he.symm |>.le
    · exact (circleReflectExtension_norm h0 hUrf hb hs hz).2.2 hl |>.le
  intro z hz w hw he
  by_cases hzo : 1 ≤ ‖z‖ <;> by_cases hwo : 1 ≤ ‖w‖
  · rw [circleReflectExtension_outer f hzo, circleReflectExtension_outer f hwo] at he
    exact hi ⟨hz, hzo⟩ ⟨hw, hwo⟩ he
  · have hn := (circleReflectExtension_norm h0 hUrf hb hs hw).1 (lt_of_not_ge hwo)
    rw [← he] at hn
    exact (hn.not_ge (hsep hz hzo)).elim
  · have hn := (circleReflectExtension_norm h0 hUrf hb hs hz).1 (lt_of_not_ge hzo)
    rw [he] at hn
    exact (hn.not_ge (hsep hw hwo)).elim
  · rw [circleReflectExtension_inner f (lt_of_not_ge hzo),
      circleReflectExtension_inner f (lt_of_not_ge hwo)] at he
    have hrz : 1 ≤ ‖rf z‖ := by
      rw [norm_rf]
      exact ((one_lt_inv₀ (norm_pos_iff.mpr (h0 z hz))).mpr (lt_of_not_ge hzo)).le
    have hrw : 1 ≤ ‖rf w‖ := by
      rw [norm_rf]
      exact ((one_lt_inv₀ (norm_pos_iff.mpr (h0 w hw))).mpr (lt_of_not_ge hwo)).le
    have hinj : Function.Injective rf := Function.LeftInverse.injective rf_rf
    exact hinj (hi ⟨hUrf hz, hrz⟩ ⟨hUrf hw, hrw⟩ (hinj he))

end
end CriticalFK.F01
