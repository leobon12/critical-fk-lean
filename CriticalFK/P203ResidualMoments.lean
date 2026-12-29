import CriticalFK.P203GaussianMoments
import CriticalFK.P201Kernel

/-! The mean-square error of a conditional field prescription equals the
expected surviving Green variance. All integrability is proved here. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203

theorem residual_lintegral {U : Window} (hU : Bornology.IsBounded (points U))
    {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U} {r : Ω → R}
    (hh : Measurable h) (hr : Measurable r) {B : ℝ}
    {m : R → ℂ → ℝ} {W : R → Window} (hp : P201.Presc U B m W)
    (hi : P201.Ident P h r m W) (φ : Test U) :
    ∫⁻ ω, ENNReal.ofReal ((h ω φ - ∫ z, m (r ω) z * φ z) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (P201.gv (points (W (r ω))) φ) ∂P := by
  obtain ⟨K, hK, hj, hc⟩ := P201.exists_kernel hU hh hr hp hi
  letI := hK
  let F : R × Fld U → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((q.2 φ - ∫ z, m q.1 z * φ z) ^ 2)
  have hF : Measurable F :=
    (((P201.meas_ev φ).comp measurable_snd).sub
      ((hp.mm φ).comp measurable_fst)).pow_const 2 |>.ennreal_ofReal
  calc
    _ = ∫⁻ q, F q ∂P.map (fun ω => (r ω, h ω)) :=
      (lintegral_map hF (hr.prodMk hh)).symm
    _ = ∫⁻ x, ∫⁻ T, F (x, T) ∂K x ∂P.map r := by
      rw [hj, Measure.lintegral_compProd hF]
    _ = ∫⁻ x, ENNReal.ofReal (P201.gv (points (W x)) φ) ∂P.map r := by
      apply lintegral_congr_ae
      filter_upwards [hc] with x hx
      have hm := prescribed_centered_second_moment hU (hp.le x) hx φ
      change (∫⁻ T, ENNReal.ofReal ((T φ - ∫ z, m x z * φ z) ^ 2) ∂K x) = _
      rw [← ofReal_integral_eq_lintegral_ofReal hm.1.integrable_sq
        (Eventually.of_forall fun T => sq_nonneg _), hm.2]
    _ = _ := lintegral_map (hp.mg φ |>.ennreal_ofReal) hr

theorem residual_square_integral {U : Window} (hU : Bornology.IsBounded (points U))
    {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U} {r : Ω → R}
    (hh : Measurable h) (hr : Measurable r) {B : ℝ}
    {m : R → ℂ → ℝ} {W : R → Window} (hp : P201.Presc U B m W)
    (hi : P201.Ident P h r m W) (φ : Test U) :
    Integrable (fun ω => (h ω φ - ∫ z, m (r ω) z * φ z) ^ 2) P ∧
      (∫ ω, (h ω φ - ∫ z, m (r ω) z * φ z) ^ 2 ∂P) =
        ∫ ω, P201.gv (points (W (r ω))) φ ∂P := by
  have hv0 : ∀ ω, 0 ≤ P201.gv (points (W (r ω))) φ :=
    fun ω => P201.gv_nonneg hU (hp.le (r ω)) φ
  have hvi : Integrable (fun ω => P201.gv (points (W (r ω))) φ) P :=
    Integrable.of_bound ((hp.mg φ).comp hr).aestronglyMeasurable (P201.gv (points U) φ)
      (Eventually.of_forall fun ω =>
        (Real.norm_of_nonneg (hv0 ω)).le.trans (P201.gv_mono hU (hp.le (r ω)) le_rfl φ))
  have he := residual_lintegral hU hh hr hp hi φ
  have hsm : Measurable (fun ω => (h ω φ - ∫ z, m (r ω) z * φ z) ^ 2) :=
    (((P201.meas_ev φ).comp hh).sub ((hp.mm φ).comp hr)).pow_const 2
  have hs0 : ∀ ω, 0 ≤ (h ω φ - ∫ z, m (r ω) z * φ z) ^ 2 := fun ω => sq_nonneg _
  have hs : Integrable (fun ω => (h ω φ - ∫ z, m (r ω) z * φ z) ^ 2) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable hsm.aestronglyMeasurable
      (Eventually.of_forall hs0)).1
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hvi (Eventually.of_forall hv0)]
    exact ENNReal.ofReal_ne_top
  refine ⟨hs, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall hs0),
    ← ofReal_integral_eq_lintegral_ofReal hvi (Eventually.of_forall hv0)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hs0) (integral_nonneg hv0)).1 he

end CriticalFK.P203
