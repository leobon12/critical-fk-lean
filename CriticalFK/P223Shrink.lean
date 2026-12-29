import CriticalFK.P220Experiments
import CriticalFK.S11StatementsShields
import IGBlueprint.Lib.N21_2AnchorRestrict
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib

/-! P223: copies which are drawn conditioned on the field in `U` are also copies conditioned on the field in a smaller
window `W`, for another coupling kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

theorem localField_le {U W : Window} (h : W ≤ U) {J₁ J₂ : AuxiliaryField} (e : localField U J₁ = localField U J₂) :
    localField W J₁ = localField W J₂ := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff_window.1 e
  refine Lib.N21_2.reduce_eq_iff_window.2 ⟨j, ?_⟩
  have r : ∀ k : PlaneField, restrictField W k = restrictField W (restrictField U k) := fun k =>
    (Lib.N21_2.restrictField_trans h le_top k).symm
  rw [r J₁.rep, r J₂.rep, hj]
  exact Lib.N21_2.restrict_shift h _ _

/-- The law of all copies. -/
def copiesLaw (U : Window) (κ : Kernel (LocalAuxiliaryField U) ExtensionArray) : Measure ExtensionArray :=
  (auxiliaryLaw.map (localField U)).bind κ

theorem ae_copies {U : Window} {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} {A : Set ExtensionArray} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x, J ∈ A) : ∀ᵐ J ∂copiesLaw U κ, J ∈ A := by
  show copiesLaw U κ Aᶜ = 0
  rw [copiesLaw, Measure.bind_apply hA.compl κ.measurable.aemeasurable]
  exact (lintegral_congr_ae (h.mono fun x hx => show κ x Aᶜ = 0 from hx)).trans lintegral_zero

theorem copies_prob {U : Window} {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ) :
    IsProbabilityMeasure (copiesLaw U κ) := by
  have : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) := (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  refine ⟨?_⟩
  rw [copiesLaw, Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]
  refine (lintegral_congr_ae ((P220.conditional_probability U κ hκ).mono fun x hx => (hx.measure_univ : κ x univ = 1))).trans ?_
  simp

/-- Each copy has the law of the field. -/
theorem copies_eval {U : Window} {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ) (n : ℕ) :
    (copiesLaw U κ).map (fun J => J n) = auxiliaryLaw := by
  have hk : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hk.1
  have : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) := (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  have h2 : (auxiliaryLaw.map (localField U)).bind (exteriorKernel U) = auxiliaryLaw := by
    have m : Measurable fun J : AuxiliaryField => (localField U J, J) := (P200.Aux.measurable_part U).prodMk measurable_id
    have h3 : (auxiliaryLaw.map fun J => (localField U J, J)).map Prod.snd = _ := congrArg (Measure.map Prod.snd) hk.2
    have h4 : (auxiliaryLaw.map fun J => (localField U J, J)).map Prod.snd = auxiliaryLaw := by
      rw [Measure.map_map measurable_snd m]; exact Measure.map_id
    have h5 := Measure.snd_compProd (auxiliaryLaw.map (localField U)) (exteriorKernel U)
    exact (h5.symm.trans h3.symm).trans h4
  refine Eq.trans ?_ h2
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_pi_apply n) hA, copiesLaw,
    Measure.bind_apply (measurable_pi_apply n hA) κ.measurable.aemeasurable,
    Measure.bind_apply hA (exteriorKernel U).measurable.aemeasurable]
  refine lintegral_congr_ae ((hκ n).mono fun x hx => ?_)
  show κ x _ = exteriorKernel U x A
  rw [← hx, Measure.map_apply (measurable_pi_apply n) hA]

theorem ae_copies_all {U : Window} {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ)
    {G : AuxiliaryField → Prop} (h : ∀ᵐ J ∂auxiliaryLaw, G J) : ∀ᵐ J ∂copiesLaw U κ, ∀ s, G (J s) :=
  ae_all_iff.2 fun s => ae_of_ae_map (measurable_pi_apply s).aemeasurable (by rw [copies_eval hκ s]; exact h)

theorem ae_copies_local {U : Window} {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ) :
    ∀ᵐ J ∂copiesLaw U κ, ∀ s, localField U (J s) = localField U (J 0) := by
  let _ := P220.localAuxiliary_standardBorel U
  have m : ∀ s, Measurable fun J : ExtensionArray => localField U (J s) := fun s =>
    (P200.Aux.measurable_part U).comp (measurable_pi_apply s)
  have hA : MeasurableSet {J : ExtensionArray | ∀ s, localField U (J s) = localField U (J 0)} := by
    rw [show {J : ExtensionArray | ∀ s, localField U (J s) = localField U (J 0)} =
      ⋂ s, {J | localField U (J s) = localField U (J 0)} by ext; simp]
    exact MeasurableSet.iInter fun s => measurableSet_eq_fun (m s) (m 0)
  refine ae_copies hA ((P220.conditional_localField U κ hκ).mono fun x hx => hx.mono fun J hJ s => ?_)
  rw [hJ s, hJ 0]

/-- **The smaller window.** -/
theorem exists_shrink {U W : Window} (h : W ≤ U) {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ) :
    ∃ κ' : Kernel (LocalAuxiliaryField W) ExtensionArray, ConditionalMarginals W κ' ∧ copiesLaw W κ' = copiesLaw U κ := by
  let _ : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  have : IsProbabilityMeasure (copiesLaw U κ) := copies_prob hκ
  have : Nonempty ExtensionArray := ⟨fun _ => reduceField commonPeriod 0⟩
  have mW := P200.Aux.measurable_part W
  set ν := copiesLaw U κ with hν
  set X : ExtensionArray → LocalAuxiliaryField W := fun J => localField W (J 0) with hX
  have mX : Measurable X := mW.comp (measurable_pi_apply 0)
  have hXl : ν.map X = auxiliaryLaw.map (localField W) := by
    rw [← copies_eval hκ 0, Measure.map_map mW (measurable_pi_apply 0)]; rfl
  have hd := compProd_map_condDistrib (μ := ν) (X := X) (Y := id) mX.aemeasurable measurable_id.aemeasurable
  refine ⟨condDistrib id X ν, fun n => ?_, ?_⟩
  · have hk : IsExteriorKernel W (exteriorKernel W) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel W)
    have : IsMarkovKernel (exteriorKernel W) := hk.1
    have : IsProbabilityMeasure (ν.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
    have e : (ν.map X) ⊗ₘ (condDistrib id X ν).map (fun a => a n) = (ν.map X) ⊗ₘ exteriorKernel W := by
      rw [Measure.compProd_map (measurable_pi_apply n), hd, Measure.map_map (by fun_prop) (mX.prodMk measurable_id), hXl]
      refine Eq.trans ?_ hk.2
      have m : Measurable fun J : AuxiliaryField => (localField W J, J) := mW.prodMk measurable_id
      rw [← copies_eval hκ n, Measure.map_map m (measurable_pi_apply n)]
      refine Measure.map_congr ((ae_copies_local hκ).mono fun J hJ => ?_)
      exact Prod.ext (localField_le h (hJ n).symm) rfl
    have h2 := Kernel.ae_eq_of_compProd_eq e
    rw [hXl] at h2
    exact h2.mono fun x hx => by rw [← hx, Kernel.map_apply _ (measurable_pi_apply n)]
  · have h1 := condDistrib_comp_map (μ := ν) (X := X) (Y := id) mX.aemeasurable measurable_id.aemeasurable
    rw [Measure.map_id, hXl] at h1
    exact h1

end CriticalFK.P223
