import CriticalFK.P1155Stage
import LQGMetric.Prob.CondIndepEv

/-! P1208: independence given the field modulo the period passes to independence given the field
and the base record, and survives conditioning on a base event. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open LQGMetric
open QuantumZipper.LateralGerm (aeClosure)
namespace CriticalFK.P1208

section Cond
variable {Ω : Type} {𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}

theorem cond_ac (A : Set Ω) : ProbabilityTheory.cond M A ≪ M :=
  ProbabilityTheory.cond_absolutelyContinuous

theorem condExp_cond [IsProbabilityMeasure M] (h𝒦 : 𝒦 ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[𝒦] A)
    {f : Ω → ℝ} (hf : Integrable f M) :
    M[f | 𝒦] =ᵐ[ProbabilityTheory.cond M A] (ProbabilityTheory.cond M A)[f | 𝒦] := by
  have hi : ∀ {u : Ω → ℝ}, Integrable u M → Integrable u (ProbabilityTheory.cond M A) := fun {u} hu => by
    by_cases h0 : M A = 0
    · rw [cond_eq_zero_of_meas_eq_zero h0]; exact integrable_zero_measure
    · exact hu.integrableOn.smul_measure (ENNReal.inv_ne_top.2 h0)
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒦 (hi hf)
    (fun s _ _ => (hi integrable_condExp).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  have e : ∀ u : Ω → ℝ, ∫ ω in s, u ω ∂ProbabilityTheory.cond M A =
      (M A)⁻¹.toReal • ∫ ω in s ∩ A, u ω ∂M := fun u => by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict (h𝒦 _ hs)]
  rw [e, e, setIntegral_condExp h𝒦 hf (hs.inter hA)]

end Cond

variable {Ω : Type} {𝒢 κ base child ℬ ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {M : Measure Ω}

theorem ci_transfer [IsProbabilityMeasure M] (hκ : κ ≤ mΩ) (hchild : child ≤ mΩ) (hℬ : ℬ ≤ mΩ)
    (hℛ : ℛ ≤ mΩ) (h𝒢 : 𝒢 ≤ κ) (hbase : base ≤ child)
    (h : CondIndepEv 𝒢 (child ⊔ κ) ℬ M) (hcl : ℛ ≤ aeClosure (ℬ ⊔ (κ ⊔ base)) M)
    {A : Set Ω} (hA : MeasurableSet[base] A) :
    CondIndepEv (κ ⊔ base) child ℛ (ProbabilityTheory.cond M A) := by
  have hb0 : base ≤ mΩ := hbase.trans hchild
  have h𝒦 : κ ⊔ base ≤ mΩ := sup_le hκ hb0
  have h𝒜 : child ⊔ κ ≤ mΩ := sup_le hchild hκ
  have h𝒢0 : 𝒢 ≤ mΩ := h𝒢.trans hκ
  have h𝒢𝒦 : 𝒢 ≤ κ ⊔ base := h𝒢.trans le_sup_left
  have h𝒦𝒜 : κ ⊔ base ≤ child ⊔ κ := sup_le le_sup_right (hbase.trans le_sup_left)
  -- the conditioning field is enlarged
  have s1 : CondIndepEv (κ ⊔ base) child ℬ M := by
    refine (condIndepEv_of_condExp_sup_eq h𝒦 hℬ hchild fun b hb => ?_).symm
    have e : child ⊔ (κ ⊔ base) = child ⊔ κ := le_antisymm (sup_le le_sup_left h𝒦𝒜)
      (sup_le le_sup_left (le_sup_left.trans le_sup_right))
    have h1 := condExp_sup_eq_of_condIndepEv h𝒢0 h𝒜 hℬ h hb
    rw [sup_eq_left.2 (h𝒢𝒦.trans h𝒦𝒜)] at h1
    rw [e]
    have h2 : M[M⟦b | child ⊔ κ⟧ | κ ⊔ base] =ᵐ[M] M⟦b | κ ⊔ base⟧ :=
      condExp_condExp_of_le h𝒦𝒜 h𝒜
    have h3 : M[M⟦b | child ⊔ κ⟧ | κ ⊔ base] =ᵐ[M] M[M⟦b | 𝒢⟧ | κ ⊔ base] := condExp_congr_ae h1
    have h4 : M[M⟦b | 𝒢⟧ | κ ⊔ base] = M⟦b | 𝒢⟧ :=
      condExp_of_stronglyMeasurable h𝒦 (stronglyMeasurable_condExp.mono h𝒢𝒦) integrable_condExp
    rw [h4] at h3
    exact h1.trans (h3.symm.trans h2)
  have hsup : ℬ ⊔ (κ ⊔ base) ≤ mΩ := sup_le hℬ h𝒦
  have s2 : CondIndepEv (κ ⊔ base) child (ℬ ⊔ (κ ⊔ base)) M := by
    refine condIndepEv_of_condExp_sup_eq h𝒦 hchild hsup fun c hc => ?_
    rw [sup_assoc, sup_idem]
    exact condExp_sup_eq_of_condIndepEv h𝒦 hℬ hchild s1.symm hc
  intro a b ha hb
  obtain ⟨b', hb', e⟩ := hcl _ hb
  have hA𝒦 : MeasurableSet[κ ⊔ base] A := (le_sup_right : base ≤ κ ⊔ base) _ hA
  have hind : ∀ {s : Set Ω}, MeasurableSet s → Integrable (s.indicator fun _ => (1 : ℝ)) M :=
    fun hs => (integrable_const 1).indicator hs
  have ham := hchild _ ha
  have hbm := hℛ _ hb
  have e1 : M⟦a ∩ b | κ ⊔ base⟧ =ᵐ[M] M⟦a ∩ b' | κ ⊔ base⟧ :=
    condExp_congr_ae (indicator_ae_eq_of_ae_eq_set (EventuallyEqSet.inter EventuallyEqSet.rfl e))
  have e2 : M⟦b | κ ⊔ base⟧ =ᵐ[M] M⟦b' | κ ⊔ base⟧ :=
    condExp_congr_ae (indicator_ae_eq_of_ae_eq_set e)
  have hM : M⟦a ∩ b | κ ⊔ base⟧ =ᵐ[M] M⟦a | κ ⊔ base⟧ * M⟦b | κ ⊔ base⟧ := by
    filter_upwards [e1, e2, s2 a b' ha hb'] with ω h1 h2 h3
    rw [h1, h3, Pi.mul_apply, Pi.mul_apply, h2]
  filter_upwards [(cond_ac A).ae_le hM, condExp_cond h𝒦 hA𝒦 (hind (ham.inter hbm)),
    condExp_cond h𝒦 hA𝒦 (hind ham), condExp_cond h𝒦 hA𝒦 (hind hbm)] with ω h1 h2 h3 h4
  rw [← h2, h1, Pi.mul_apply, Pi.mul_apply, h3, h4]

end CriticalFK.P1208
