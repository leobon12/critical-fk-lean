import CriticalFK.P206LocalDisintegration
import CriticalFK.P206Coding
import CriticalFK.P200Field
import CriticalFK.S10StatementsWalls

/-! The two shape intensities have a common local conditioning kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

theorem local_auxiliary_standardBorel (V : Window) (hV : (points V).Nonempty) :
    StandardBorelSpace (LocalAuxiliaryField V) := by
  let : Fact (points V).Nonempty := ⟨hV⟩
  let := LQGMetric.standardBorelSpace_distOn V
  exact standardBorel_retract (encode := fun J : LocalAuxiliaryField V => J.rep)
    (Lib.N21_2Fin.measurable_rep commonPeriod_pos)
    (Lib.N21_2Fin.measurable_reduce _) (Lib.N21_2Fin.reduce_rep commonPeriod_pos)

theorem restrict_local_kernel
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {R : X → Y} {κ : Kernel X Z} {θ : Kernel Y Z}
    {C E : Set Z} (hE : MeasurableSet E) (hEC : E ⊆ C)
    (h : ∀ᵐ x ∂μ, (κ x).restrict C = θ (R x)) :
    ∀ᵐ x ∂μ, (κ.restrict hE) x = (θ.restrict hE) (R x) := by
  filter_upwards [h] with x hx
  change (κ x).restrict E = (θ (R x)).restrict E
  rw [← hx, Measure.restrict_restrict hE, inter_eq_left.mpr hEC]

/-- The actual restricted loop and arc intensities are read from the
same local field. The selected versions are s-finite on every local input. -/
theorem local_shape_intensities (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (V : Window) (hV : (points V).Nonempty)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    ∃ κ : Kernel (LocalAuxiliaryField V) S10.Wall,
      ∃ η : Kernel (LocalAuxiliaryField V) ArcData,
        IsSFiniteKernel κ ∧ IsSFiniteKernel η ∧
        (∀ᵐ J ∂auxiliaryLaw, ((loopIntensity p).restrict hE) J = κ (localField V J)) ∧
        (∀ᵐ J ∂auxiliaryLaw, ((arcIntensity q B).restrict hF) J = η (localField V J)) := by
  let := auxiliary_standardBorel
  let := local_auxiliary_standardBorel V hV
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.1.1
  have hD : IsExteriorKernel V (exteriorKernel V) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel V)
  let := hD.1
  obtain ⟨K, hK⟩ := (hL p B hball).2.2.2.2.2.2.2.2.2.2.1 V
  obtain ⟨L, hL'⟩ := (hL q B hball).2.2.2.2.2.2.2.2.2.1 V
  let κ := (loopIntensity p).restrict hE
  let η := (arcIntensity q B).restrict hF
  have hk := local_intensity_sfinite_version auxiliaryLaw (localField V)
    (P200.Aux.measurable_part V) (exteriorKernel V) hD.2 κ (K.restrict hE)
      (restrict_local_kernel hE hEV hK)
  have hl := local_intensity_sfinite_version auxiliaryLaw (localField V)
    (P200.Aux.measurable_part V) (exteriorKernel V) hD.2 η (L.restrict hF)
      (restrict_local_kernel hF hFV hL')
  exact ⟨κ ∘ₖ exteriorKernel V, η ∘ₖ exteriorKernel V,
    inferInstance, inferInstance, hk.2, hl.2⟩

/-- Given the local field and both shapes in that window, the entire
auxiliary field still has its original exterior conditional kernel. -/
theorem local_shape_joint (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (V : Window) (hV : (points V).Nonempty)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    ∃ θ : Kernel (LocalAuxiliaryField V) (S10.Wall × ArcData),
      IsSFiniteKernel θ ∧
      (auxiliaryLaw.compProd
        (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF))).map
        (fun x => ((localField V x.1, x.2), x.1)) =
      ((auxiliaryLaw.map (localField V)).compProd θ).compProd
        ((exteriorKernel V).comap Prod.fst measurable_fst) := by
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.1.1
  have hD : IsExteriorKernel V (exteriorKernel V) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel V)
  let := hD.1
  obtain ⟨κ, η, hκ, hη, he, hf⟩ :=
    local_shape_intensities hB hL p q B hball V hV E F hE hF hEV hFV
  let := hκ
  let := hη
  refine ⟨κ.prod η, inferInstance, ?_⟩
  apply local_intensity_joint auxiliaryLaw (localField V) (P200.Aux.measurable_part V)
    (exteriorKernel V) hD.2 _ (κ.prod η)
  filter_upwards [he, hf] with J hJ hJ'
  rw [Kernel.prod_apply, Kernel.prod_apply, hJ, hJ']

end CriticalFK.P206
