import CriticalFK.S44StatementsMap
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! P461, part 8: a holomorphic map with positive imaginary part, real on a segment, is increasing there. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
namespace CriticalFK.P461

theorem rect_mono {ψ : ℂ → ℂ} {r1 r2 h : ℝ} (hr : r1 ≤ r2) (hh : 0 < h) (hc : ContinuousOn ψ (Icc r1 r2 ×ℂ Icc 0 h))
    (hd : DifferentiableOn ℂ ψ (Ioo r1 r2 ×ℂ Ioo 0 h)) (hi : ∀ z ∈ Icc r1 r2 ×ℂ Icc 0 h, 0 ≤ (ψ z).im)
    (h0 : ∀ x ∈ Icc r1 r2, (ψ (x : ℝ)).im = 0) : (ψ r1).re ≤ (ψ r2).re := by
  by_contra hlt
  push Not at hlt
  have hside : ∀ r ∈ Icc r1 r2, ContinuousOn (fun y : ℝ => ψ (r + y * I)) (Icc 0 h) := fun r hrr =>
    hc.comp (by fun_prop) fun y hy => by simpa [mem_reProdIm] using ⟨hrr, hy⟩
  have hs1 := hside r1 ⟨le_rfl, hr⟩
  have hs2 := hside r2 ⟨hr, le_rfl⟩
  set D : ℝ → ℝ := fun y => (ψ (r1 + y * I)).re - (ψ (r2 + y * I)).re with hD
  have hDc : ContinuousOn D (Icc 0 h) := (continuous_re.comp_continuousOn hs1).sub (continuous_re.comp_continuousOn hs2)
  have hD0 : 0 < D 0 := by simp only [hD]; push_cast; simpa using hlt
  have hev : ∀ᶠ y in 𝓝[Icc 0 h] (0 : ℝ), 0 < D y := (hDc 0 ⟨le_rfl, hh.le⟩).tendsto.eventually (lt_mem_nhds hD0)
  obtain ⟨t, ht, htD⟩ : ∃ t ∈ Ioc 0 h, ∀ y ∈ Icc 0 t, 0 < D y := by
    obtain ⟨u, hu, hu'⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min h (u / 2), ⟨lt_min hh (by linarith), min_le_left _ _⟩, fun y hy => hu' ⟨?_, hy.1, hy.2.trans (min_le_left _ _)⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    linarith [hy.2.trans (min_le_right _ _)]
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 h := Icc_subset_Icc_right ht.2
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn ψ (r1 : ℂ) (r2 + t * I) (by
      refine hc.mono ?_
      simp only [ofReal_re, ofReal_im, add_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add,
        uIcc_of_le hr, uIcc_of_le ht.1.le]
      exact reProdIm_subset_iff.2 (prod_mono_right hsub)) (by
      refine hd.mono ?_
      simp only [ofReal_re, ofReal_im, add_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add,
        min_eq_left hr, max_eq_right hr, min_eq_left ht.1.le, max_eq_right ht.1.le]
      exact reProdIm_subset_iff.2 (prod_mono_right (Ioo_subset_Ioo_right ht.2)))
  simp only [ofReal_re, ofReal_im, add_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add,
    ofReal_zero, zero_mul, smul_eq_mul] at hrect
  have hbot : ContinuousOn (fun x : ℝ => ψ x) (Icc r1 r2) :=
    hc.comp continuous_ofReal.continuousOn fun x hx => by simpa [mem_reProdIm] using ⟨hx, hh.le⟩
  have htop : ContinuousOn (fun x : ℝ => ψ (x + t * I)) (Icc r1 r2) :=
    hc.comp (by fun_prop) fun x hx => by simpa [mem_reProdIm] using ⟨hx, ht.1.le, ht.2⟩
  have i1 : IntervalIntegrable (fun x : ℝ => ψ x) volume r1 r2 := (uIcc_of_le hr ▸ hbot).intervalIntegrable
  have i2 : IntervalIntegrable (fun x : ℝ => ψ (x + t * I)) volume r1 r2 := (uIcc_of_le hr ▸ htop).intervalIntegrable
  have i3 : IntervalIntegrable (fun y : ℝ => ψ (r1 + y * I)) volume 0 t := (uIcc_of_le ht.1.le ▸ hs1.mono hsub).intervalIntegrable
  have i4 : IntervalIntegrable (fun y : ℝ => ψ (r2 + y * I)) volume 0 t := (uIcc_of_le ht.1.le ▸ hs2.mono hsub).intervalIntegrable
  have e1 : (∫ x in r1..r2, ψ x).im = 0 := by
    rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm i1]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hr] at hx
    exact h0 x ⟨hx.1.le, hx.2⟩
  have e2 : 0 ≤ (∫ x in r1..r2, ψ (x + t * I)).im := by
    rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm i2]
    exact intervalIntegral.integral_nonneg hr fun x hx => hi _ (by simpa [mem_reProdIm] using ⟨hx, ht.1.le, ht.2⟩)
  have e3 : (∫ y in (0 : ℝ)..t, ψ (r1 + y * I)).re - (∫ y in (0 : ℝ)..t, ψ (r2 + y * I)).re = ∫ y in (0 : ℝ)..t, D y := by
    rw [← reCLM_apply, ← reCLM_apply, ← reCLM.intervalIntegral_comp_comm i3, ← reCLM.intervalIntegral_comp_comm i4,
      ← intervalIntegral.integral_sub (uIcc_of_le ht.1.le ▸ continuous_re.comp_continuousOn (hs1.mono hsub)).intervalIntegrable
        (uIcc_of_le ht.1.le ▸ continuous_re.comp_continuousOn (hs2.mono hsub)).intervalIntegrable]
    rfl
  have e4 : 0 < ∫ y in (0 : ℝ)..t, D y := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((uIcc_of_le ht.1.le ▸ hDc.mono hsub).intervalIntegrable)
      (fun y hy => htD y (Ioo_subset_Icc_self hy)) ht.1
  have e5 := congrArg Complex.im hrect
  simp only [add_im, sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, zero_im] at e5
  linarith

end CriticalFK.P461
