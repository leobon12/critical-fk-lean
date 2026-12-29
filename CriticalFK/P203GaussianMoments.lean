import CriticalFK.P38LayerEnergy

/-! Centered moments of a prescribed field, including zero variance. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint

namespace CriticalFK.P203

theorem gaussian_law_of_characters {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {a v : ℝ}
    (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂P = charGaussian (t * a) (t ^ 2 * v)) :
    P.map X = gaussianReal a v.toNNReal := by
  letI : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hX.aemeasurable (by fun_prop)]
  have ht := h t
  unfold cis charGaussian at ht
  simp only [Complex.ofReal_mul] at ht
  rw [ht]
  congr 1
  rw [Real.coe_toNNReal v hv]
  push_cast
  ring

theorem centered_second_moment {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {a v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂P = charGaussian (t * a) (t ^ 2 * v)) :
    MemLp (fun ω => X ω - a) 2 P ∧ ∫ ω, (X ω - a) ^ 2 ∂P = v := by
  have he := gaussian_law_of_characters hX hv h
  have hm : Measurable fun ω => X ω - a := hX.sub_const a
  have hz : P.map (fun ω => X ω - a) = gaussianReal 0 v.toNNReal := by
    change P.map ((fun x : ℝ => x - a) ∘ X) = _
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x - a) hX,
      he, gaussianReal_map_sub_const, sub_self]
  have hL : MemLp (fun ω => X ω - a) 2 P := by
    have hg := memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 2
    rw [← hz] at hg
    exact (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).1 hg
  have hLaw : HasLaw (fun ω => X ω - a) (gaussianReal 0 v.toNNReal) P :=
    ⟨hm.aemeasurable, hz⟩
  have hmean : ∫ ω, X ω - a ∂P = 0 := by
    rw [hLaw.integral_eq, integral_id_gaussianReal]
  have hvar : Var[fun ω => X ω - a; P] = v := by
    rw [hLaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal v hv]
  rw [variance_eq_integral hm.aemeasurable, hmean] at hvar
  exact ⟨hL, by simpa only [sub_zero] using hvar⟩

theorem prescribed_centered_second_moment {U W : Window}
    (hU : Bornology.IsBounded (points U)) (hW : W ≤ U)
    {P : Measure (Fld U)} [IsProbabilityMeasure P] {m : ℂ → ℝ}
    (h : ∀ φ : Test U, ∫ T, cis (T φ) ∂P =
      charGaussian (∫ z, m z * φ z) (P201.gv (points W) φ)) (φ : Test U) :
    MemLp (fun T : Fld U => T φ - ∫ z, m z * φ z) 2 P ∧
      ∫ T, (T φ - ∫ z, m z * φ z) ^ 2 ∂P = P201.gv (points W) φ := by
  refine centered_second_moment (P201.meas_ev φ) (P201.gv_nonneg hU hW φ) fun t => ?_
  have ht := h (t • φ)
  rw [P201.gv_smul] at ht
  have he : ∫ z, m z * (t • φ : Test U) z = t * ∫ z, m z * φ z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by change m z * (t * φ z) = _; ring
  rw [he] at ht
  rw [← ht]
  exact integral_congr_ae (Eventually.of_forall fun T => by simp)

end CriticalFK.P203
