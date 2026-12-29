import CriticalFK.P1208Mul
import CriticalFK.P1208CI
import CriticalFK.P1208Conv

/-! P1208: in the experiment, all events of the two records together are fresh in the directions
inside the intersection of the two sides. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

/-- Conditioning on a larger event does not change freshness. -/
theorem fresh_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
    {A E : Set Ω} (hEm : MeasurableSet E) (hEA : E ⊆ A) (h0 : M A ≠ 0)
    {K : Ω → PlaneField} {θ : Dir} :
    Fresh (ProbabilityTheory.cond M A) K θ (E.indicator fun _ => 1) ↔
      Fresh M K θ (E.indicator fun _ => 1) := by
  have e : ∀ φ : PlaneTest, ∫ ω, E.indicator (fun _ => (1 : ℂ)) ω * cis (K ω φ)
      ∂ProbabilityTheory.cond M A =
      ((M A)⁻¹.toReal : ℂ) * ∫ ω, E.indicator (fun _ => (1 : ℂ)) ω * cis (K ω φ) ∂M := fun φ => by
    have e1 : ∀ ω, E.indicator (fun _ => (1 : ℂ)) ω * cis (K ω φ) =
        E.indicator (fun ω => cis (K ω φ)) ω := fun ω => by by_cases h : ω ∈ E <;> simp [h]
    simp only [e1]
    rw [integral_indicator hEm, integral_indicator hEm, ProbabilityTheory.cond, Measure.restrict_smul,
      integral_smul_measure, Measure.restrict_restrict hEm, inter_eq_left.2 hEA]
    rfl
  have hne : ((M A)⁻¹.toReal : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨?_, ?_⟩)
    · exact ENNReal.inv_ne_zero.2 (measure_ne_top M A)
    · exact ENNReal.inv_ne_top.2 h0
  refine forall_congr' fun t => forall_congr' fun χ => ?_
  rw [e, e, mul_left_comm]
  exact mul_right_inj' hne

variable {Ω : Type} {𝒜 ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}

/-- **Two fresh events, with everything which the two lifts say about the integer shift.** -/
theorem fresh_core [IsProbabilityMeasure M] {r : ℝ} (hr : 0 < r) {K K' : Ω → PlaneField}
    (hlaw : M.map (fun ω => (reduceField r (K ω) : WPField r)) = wpField r)
    (hKK : ∀ᵐ ω ∂M, reduceField r (K ω) = reduceField r (K' ω))
    (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ) (hK : Measurable[𝒜] K) (hK' : Measurable[ℬ] K')
    (hci : CondIndepEv (MeasurableSpace.comap (fun ω => (reduceField r (K ω) : WPField r))
      inferInstance) 𝒜 ℬ M)
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[𝒜] E₁) (hE₂ : MeasurableSet[ℬ] E₂) {θ : Dir}
    (h1 : Fresh M K θ (E₁.indicator fun _ => 1)) (h2 : Fresh M K' θ (E₂.indicator fun _ => 1))
    {φ₀ : PlaneTest} (hz : ∫ z, φ₀ z * θ.1 z = 0) (t : ℝ) (χ : PlaneTest) {T : Set Ω}
    (hT : MeasurableSet[MeasurableSpace.comap (fun ω => K ω φ₀) inferInstance ⊔
      MeasurableSpace.comap (fun ω => K' ω φ₀) inferInstance] T) :
    ∫ ω in (E₁ ∩ E₂) ∩ T, defect K θ t χ ω ∂M = 0 := by
  have hKm : Measurable K := hK.mono h𝒜 le_rfl
  have hKm' : Measurable K' := hK'.mono hℬ le_rfl
  have hy : Measurable fun ω => K ω φ₀ := (measurable_distOn_apply φ₀).comp hKm
  have hy' : Measurable fun ω => K' ω φ₀ := (measurable_distOn_apply φ₀).comp hKm'
  have hE₁m := h𝒜 _ hE₁
  have hE₂m := hℬ _ hE₂
  have hE := hE₁m.inter hE₂m
  have i1 : ∀ {S : Set Ω}, MeasurableSet S → Integrable (S.indicator fun _ => (1 : ℂ)) M :=
    fun hS => (integrable_const 1).indicator hS
  have hd : Integrable (defect K θ t χ) M := by
    simpa using defect_int hKm (integrable_const (1 : ℂ)) θ t χ
  have hTm : MeasurableSet T := (sup_le hy.comap_le hy'.comap_le) _ hT
  have key := zero_sup (M := M) hy.comap_le hy'.comap_le (hd.indicator hE) (fun I I' hI hI' => ?_) T hT
  · rwa [setIntegral_indicator hE, inter_comm] at key
  · have hIm := hy.comap_le _ hI
    have hIm' := hy'.comap_le _ hI'
    have hI𝒜 : MeasurableSet[𝒜] I :=
      (Measurable.comap_le (m₂ := inferInstance) ((measurable_distOn_apply φ₀).comp hK)) _ hI
    have hIℬ : MeasurableSet[ℬ] I' :=
      (Measurable.comap_le (m₂ := inferInstance) ((measurable_distOn_apply φ₀).comp hK')) _ hI'
    have f1 := h1.restrict hKm (i1 hE₁m) hz hI
    have f2 := h2.restrict hKm' (i1 hE₂m) hz hI'
    rw [indicator_indicator] at f1 f2
    have f := fresh_inter hr hKm' hlaw hKK h𝒜 hℬ hK hci (hI𝒜.inter hE₁) (hIℬ.inter hE₂) f1 f2
    have hS : MeasurableSet ((I ∩ E₁) ∩ (I' ∩ E₂)) := (hIm.inter hE₁m).inter (hIm'.inter hE₂m)
    have g := (fresh_iff hKm (i1 hS) θ).1 f t χ
    rw [setIntegral_indicator hE, ← g]
    have e : (I ∩ I') ∩ (E₁ ∩ E₂) = (I ∩ E₁) ∩ (I' ∩ E₂) := by
      ext ω; simp only [mem_inter_iff]; tauto
    rw [e, ← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ (I ∩ E₁) ∩ (I' ∩ E₂) <;> simp only [indicator_of_mem, indicator_of_notMem, h,
      one_mul, zero_mul, not_false_eq_true]

end CriticalFK.P1208
