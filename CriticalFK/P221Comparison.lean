import CriticalFK.P200Field
import CriticalFK.S11DefsComparison
import CriticalFK.S10StatementsGraph

/-! Transfer to the conditional comparison experiment. Only the individual
marginals are used. The sample property need not itself be measurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
namespace CriticalFK.P221
open S10 S11

/-- Transfer an arbitrary probability-one sample property to every compared
copy, on a single event. A measurable null superset avoids assuming that the
property of the whole hierarchy is Borel. -/
theorem ae_all_extensions {P : AuxiliaryField → Prop}
    (hP : ∀ᵐ J ∂auxiliaryLaw, P J) (U : Window)
    (κ : Kernel (LocalAuxiliaryField U) ExtensionArray)
    (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x, ∀ s, P (J s) := by
  let N := toMeasurable auxiliaryLaw {J | ¬ P J}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hn : ∀ᵐ J ∂auxiliaryLaw, J ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq, N, measure_toMeasurable] using ae_iff.mp hP
  have hm : Measurable (localField U) := P200.Aux.measurable_part U
  have hk : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hk.1
  have hp : ∀ᵐ y ∂(auxiliaryLaw.map (localField U)).compProd (exteriorKernel U),
      y.2 ∉ N := by
    rw [← hk.2]
    exact (ae_map_iff (hm.prodMk measurable_id).aemeasurable
      (measurable_snd hN).compl).mpr hn
  have he := Measure.ae_ae_of_ae_compProd hp
  filter_upwards [he, ae_all_iff.mpr hκ] with x hx hxm
  apply ae_all_iff.mpr
  intro s
  have hs : ∀ᵐ J ∂(κ x).map (fun a => a s), J ∉ N := by
    rw [hxm s]
    exact hx
  filter_upwards [ae_of_ae_map (measurable_pi_apply s).aemeasurable hs] with J hJ
  by_contra hbad
  exact hJ (subset_toMeasurable auxiliaryLaw _ hbad)

/-- The complete breadth-first identification transfers simultaneously to
all copies. This is a supporting result, not a proof of P6.11: its hypothesis
is the separately owned L6.9, absent from P6.11's direct input list. -/
theorem conditional_graph_balls_of (h : S10.L6_9) :
    ∀ (U : Window) (κ : Kernel (LocalAuxiliaryField U) ExtensionArray),
      ConditionalMarginals U κ →
      ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x,
        ∀ t W, Occurs (walls false (J t)) W → ∀ s : Side,
          IsJordanWindow (sideWindow W s) →
          let G := graphAt (J t) W s
          (∀ j : ℕ,
            pt '' drawnHalfLayers (sideWindow W s) (baseMean W s)
              (baseField (J t) W s) j = graphBall G j) ∧
          (∀ L M, G.adjacent L M → G.kind L ≠ G.kind M) ∧
          ∀ L, G.vertex L → graphDistance G L < ⊤ := by
  intro U κ hκ
  exact ae_all_extensions h.1 U κ hκ

end CriticalFK.P221
