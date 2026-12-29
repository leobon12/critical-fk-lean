import CriticalFK.P30Flow
import CriticalFK.P30Chart

/-! P515: a chart carries a unit flow with its traffic density, and keeps the energy (p. 138). -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P515
open CriticalFK.S15 CriticalFK.P30

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {A : Measure X} {B : Measure Y} {T : Set Y}

theorem lineIntegral_comp (c : ConfChart A B univ T) (G : C(X, Y)) (hG : ∀ x, G x = c.g x)
    (γ : Curve X) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    lineIntegral F (G.comp γ) = lineIntegral (fun x => F (c.g x) * c.lam x) γ := by
  have h := c.lineIntegral_eq (γ := γ) (η := G.comp γ) (fun t _ _ => ⟨mem_univ _, hG _⟩) hF
  rwa [indicator_univ] at h

theorem rectifiable_comp (c : ConfChart A B univ T) (G : C(X, Y)) (hG : ∀ x, G x = c.g x)
    {L : X → ℝ} (hL : Continuous L) (hl : ∀ x, c.lam x = ENNReal.ofReal (L x)) {γ : Curve X}
    (h : eVariationOn γ univ < ∞) : eVariationOn (G.comp γ) univ < ∞ := by
  rw [← arcMeasure_univ_eq] at h ⊢
  have h1 := lineIntegral_comp c G hG γ (F := fun _ => 1) measurable_const
  simp only [lineIntegral, lintegral_const, one_mul] at h1
  rw [h1]
  obtain ⟨C, hC⟩ := (isCompact_range γ.continuous).exists_bound_of_continuousOn hL.continuousOn
  have hae : ∀ᵐ x ∂arcMeasure γ, x ∈ range γ :=
    arcMeasure_compl_of_open_part γ fun t _ _ => mem_range_self t
  calc ∫⁻ x, c.lam x ∂arcMeasure γ ≤ ∫⁻ _, ENNReal.ofReal C ∂arcMeasure γ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        rw [hl]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
    _ < ∞ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- **Transfer of a flow.** -/
theorem flow_transfer (c : ConfChart A B univ T) (G : C(X, Y)) (hG : ∀ x, G x = c.g x)
    {L : X → ℝ} (hL : Continuous L) (hl : ∀ x, c.lam x = ENNReal.ofReal (L x))
    {Q : Measure (Curve X)} {τ : X → ℝ≥0∞} (h : IsTrafficDensity A Q τ) :
    ∃ σ, IsTrafficDensity B (Q.map fun γ => G.comp γ) σ ∧ energy B σ = energy A τ := by
  obtain ⟨hτ, hr, ht⟩ := h
  have hΦ : Measurable fun γ : Curve X => G.comp γ :=
    (ContinuousMap.continuous_postcomp G).measurable
  have hr' : ∀ᵐ η : Curve Y ∂Q.map (fun γ => G.comp γ), eVariationOn η univ < ∞ := by
    refine (ae_map_iff (p := fun η : Curve Y => eVariationOn η univ < ∞) hΦ.aemeasurable
      (measurable_variation univ measurableSet_Iio)).2 ?_
    filter_upwards [hr] with γ hγ using rectifiable_comp c G hG hL hl hγ
  have hm : Measurable fun y => τ (c.h y) * (c.lam (c.h y))⁻¹ :=
    (hτ.comp c.hh).mul (c.hlam.comp c.hh).inv
  refine ⟨T.indicator fun y => τ (c.h y) * (c.lam (c.h y))⁻¹, ⟨hm.indicator c.hT, hr', ?_⟩, ?_⟩
  · refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hFm : Measurable fun x => F (c.g x) * c.lam x := (hF.comp c.hg).mul c.hlam
    have a1 := aemeasurable_arcMeasure _ hr'
    rw [traffic, Measure.lintegral_bind a1 hF.aemeasurable,
      lintegral_map' (f := fun η : Curve Y => ∫⁻ y, F y ∂arcMeasure η) ((Measure.measurable_lintegral hF).comp_aemeasurable a1) hΦ.aemeasurable]
    calc ∫⁻ γ, lineIntegral F (G.comp γ) ∂Q
        = ∫⁻ γ, ∫⁻ x, F (c.g x) * c.lam x ∂arcMeasure γ ∂Q :=
          lintegral_congr fun γ => lineIntegral_comp c G hG γ hF
      _ = ∫⁻ x, F (c.g x) * c.lam x ∂traffic Q :=
          (Measure.lintegral_bind (aemeasurable_arcMeasure Q hr) hFm.aemeasurable).symm
      _ = ∫⁻ x, τ x * (F (c.g x) * c.lam x) ∂A := by
          rw [ht, lintegral_withDensity_eq_lintegral_mul _ hτ hFm]; rfl
      _ = ∫⁻ y in T, τ (c.h y) * (c.lam (c.h y))⁻¹ * F y ∂B := by
          rw [c.area (fun y => τ (c.h y) * (c.lam (c.h y))⁻¹ * F y) (hm.mul hF), Measure.restrict_univ]
          refine lintegral_congr fun x => ?_
          simp only [c.hgx x (mem_univ x)]
          have e := ENNReal.inv_mul_cancel (c.pos x (mem_univ x)) (c.fin x (mem_univ x))
          calc τ x * (F (c.g x) * c.lam x)
              = τ x * F (c.g x) * c.lam x * ((c.lam x)⁻¹ * c.lam x) := by rw [e]; ring
            _ = _ := by ring
      _ = ∫⁻ y, F y ∂B.withDensity (T.indicator fun y => τ (c.h y) * (c.lam (c.h y))⁻¹) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ (hm.indicator c.hT) hF,
            ← lintegral_indicator c.hT]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ T <;> simp [hy]
  · have e1 : ∀ y, (T.indicator (fun y => τ (c.h y) * (c.lam (c.h y))⁻¹) y) ^ 2 =
        T.indicator (fun y => (τ (c.h y) * (c.lam (c.h y))⁻¹) ^ 2) y := fun y => by
      by_cases hy : y ∈ T <;> simp [hy]
    simp only [S15.energy, e1]
    rw [lintegral_indicator c.hT, c.area _ (hm.pow_const 2), Measure.restrict_univ]
    refine lintegral_congr fun x => ?_
    simp only [c.hgx x (mem_univ x)]
    rw [← mul_pow, mul_assoc, ENNReal.inv_mul_cancel (c.pos x (mem_univ x))
      (c.fin x (mem_univ x)), mul_one]

end CriticalFK.P515
