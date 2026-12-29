import CriticalFK.P1096Plan
import CriticalFK.P1152Record
import CriticalFK.P1152Sleeve

/-! The full intersection record on almost every fibre of the parent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1152
open S10 P801 P1096

/-- The conditional characters for the restricted field on one fibre. -/
theorem fibre_cond (X : ParentSample) {Q : Measure X.Ω} (hQ : Good X Q) {W : Window}
    (hW : W ≤ X.U) (hp : ∀ᵐ y ∂Q, (X.parent y).1.1 = W) {A : Set X.Ω}
    (h0 : ∀ φ : Test X.U, ∫ y in A, gap X φ y ∂Q = 0) (φ : Test W) :
    (∫ y in A, cis (restrictField W (X.h y) φ) ∂Q) =
      ∫ y in A, charGaussian (restrictField W (X.g y) φ)
        (greenCov (points (W ⊓ X.E y)) φ φ) ∂Q := by
  have e : ⇑(asTest X.U φ) = φ := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hW)
  have h1 := h0 (asTest X.U φ)
  unfold gap at h1
  rw [integral_sub (int_cis hQ _).integrableOn (int_char hQ _).integrableOn, sub_eq_zero] at h1
  simp only [Lib.N2_3R.restrictField_apply hW]
  rw [h1]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hp] with y hy
  rw [wdw, hy, e]

/-- **The full intersection record passes to almost every fibre.** -/
theorem Gap3_of : P1096.Gap3 := by
  intro X
  filter_upwards [X.ae_parent_subset, X.ae_measurable_restriction, X.ae_parent_fibre,
    good_fibre X, fibre_all X, X.ae_fibre X.mean, X.ae_fibre X.bounds, X.ae_fibre X.trace,
    X.ae_fibre X.arc, X.ae_fibre X.not_contained]
    with x hU hm hp hQ hc hmean hbounds htrace harc hnot
  have hp1 : ∀ᵐ y ∂X.law x, (X.parent y).1.1 = (X.parent x).1.1 := by
    filter_upwards [hp] with y hy
    rw [hy]
  refine ⟨⟨X.full.le, hm.1, hm.2, ?_, X.full.success, ae_of_all _ fun _ _ => inf_le_left,
    fun A hA hAG φ => fibre_cond X hQ hU hp1 (hc A hA hAG) φ⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact P201.meas_inf.comp (measurable_const.prodMk X.measurable_E)
  · filter_upwards [hp, hmean] with y hy h hG
    obtain ⟨h1, h2⟩ := h hG
    rw [hy] at h1 h2
    refine ⟨h1, fun φ hφ => ?_⟩
    have e : ⇑(asTest X.U φ) = φ := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hU)
    rw [Lib.N2_3R.restrictField_apply hU, h2 _ (by rw [e]; exact hφ), e]
  · filter_upwards [hp, hbounds] with y hy h hG
    have := h hG
    rwa [hy] at this
  · filter_upwards [hp, htrace] with y hy h hG
    have := h hG
    rw [hy] at this
    exact trace_restrict hU this
  · filter_upwards [hp, harc] with y hy h hG
    have := h hG
    rwa [hy] at this
  · filter_upwards [hp, hnot] with y hy h hG
    have := h hG
    rwa [hy] at this

#print axioms Gap3_of

end CriticalFK.P1152
