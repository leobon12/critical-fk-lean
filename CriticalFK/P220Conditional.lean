import CriticalFK.P220GraphBridge
import CriticalFK.P200Field
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Transfer of single-field a.e. properties to every conditional copy.
Only the specified marginals are used. No independence is introduced. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem ae_exteriorKernel (U : Window) (P : S10.AuxiliaryField → Prop)
    (hP : ∀ᵐ J ∂S10.auxiliaryLaw, P J) :
    ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U),
      ∀ᵐ J ∂S10.exteriorKernel U x, P J := by
  have hk : S10.IsExteriorKernel U (S10.exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (S10.exteriorKernel U) := hk.1
  have hg : Measurable (fun J : S10.AuxiliaryField => (S10.localField U J, J)) :=
    (P200.Aux.measurable_part U).prodMk measurable_id
  have : IsProbabilityMeasure (S10.auxiliaryLaw.map (S10.localField U)) :=
    (Measure.isProbabilityMeasure_map_iff
      (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  have hm : ((S10.auxiliaryLaw.map (S10.localField U)).compProd
      (S10.exteriorKernel U)).map Prod.snd = S10.auxiliaryLaw := by
    rw [← hk.2, Measure.map_map measurable_snd hg]
    exact Measure.map_id
  apply Measure.ae_ae_of_ae_compProd (p := fun z => P z.2)
  apply ae_of_ae_map measurable_snd.aemeasurable
  rwa [hm]

/-- `P` itself need not be declared measurable: the proof pulls a null-set
cover back through measurable projections, rather than mapping `P` as a set. -/
theorem ae_conditional_copies (U : Window)
    (κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray)
    (hκ : ConditionalMarginals U κ) (P : S10.AuxiliaryField → Prop)
    (hP : ∀ᵐ J ∂S10.auxiliaryLaw, P J) :
    ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U),
      ∀ᵐ J ∂κ x, ∀ s, P (J s) := by
  filter_upwards [ae_exteriorKernel U P hP, ae_all_iff.mpr hκ] with x hx hmap
  apply ae_all_iff.mpr
  intro s
  apply ae_of_ae_map (measurable_pi_apply s).aemeasurable
  rwa [hmap s]

theorem conditional_gasket_reachability_of (h : S10.L6_9)
    (d : DepthReader) (hd : IsGraphDepth d) (U : Window)
    (κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray)
    (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U), ∀ᵐ J ∂κ x,
      ∀ t W, S10.Occurs (S10.walls false (J t)) W → ∀ s : Side,
      S10.IsJordanWindow (S10.sideWindow W s) → ∀ root i V,
      comparisonWalls (J t) root = some W → comparisonWalls (J t) i = some V →
      (S10.graphAt (J t) W s).vertex V.loop → d (comparisonWalls (J t)) root i < ⊤ :=
  ae_conditional_copies U κ hκ _ (gasket_reachability_of h d hd)

end CriticalFK.P220
