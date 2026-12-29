import CriticalFK.P220Conditional
import CriticalFK.P206Coding

/-! The comparison experiment is inhabited, including for empty windows.
Arbitrary conditional couplings retain the same local field on one event. -/
noncomputable section
open MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11 S10

/-- The fiber argument of P208, isolated from unrelated Palm-law statements. -/
theorem localAuxiliary_standardBorel (U : Window) :
    StandardBorelSpace (LocalAuxiliaryField U) := by
  by_cases hU : (points U).Nonempty
  swap
  · let : Subsingleton (Fld U) := Lib.N25_2.subsingleton_fld hU
    have : Subsingleton (LocalAuxiliaryField U) := by
      constructor
      intro x y
      induction x using Quot.inductionOn with
      | _ f =>
        induction y using Quot.inductionOn with
        | _ g => exact congrArg (reduceField commonPeriod) (Subsingleton.elim f g)
    exact P206.standardBorel_retract (encode := fun _ : LocalAuxiliaryField U => ())
      (decode := fun _ : Unit => reduceField commonPeriod (0 : Fld U))
      measurable_const measurable_const (fun _ => Subsingleton.elim _ _)
  let : Fact (points U).Nonempty := ⟨hU⟩
  let : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  exact P206.standardBorel_retract
    (encode := fun J : LocalAuxiliaryField U => J.rep)
    (Lib.N21_2Fin.measurable_rep commonPeriod_pos)
    (Lib.N21_2Fin.measurable_reduce _) (Lib.N21_2Fin.reduce_rep commonPeriod_pos)

/-- The selected exterior kernel is supported on the retained field fiber. -/
theorem exteriorKernel_fiber (U : Window) :
    ∀ᵐ j ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂exteriorKernel U j,
      localField U J = j := by
  let := localAuxiliary_standardBorel U
  have hK : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hK.1
  apply Measure.ae_ae_of_ae_compProd
    (p := fun x => localField U x.2 = x.1)
  rw [← hK.2]
  apply (ae_map_iff ((P200.Aux.measurable_part U).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun ((P200.Aux.measurable_part U).comp measurable_snd)
      measurable_fst)).mpr
  exact Filter.Eventually.of_forall (fun _ => rfl)



def diagonalCopies (J : S10.AuxiliaryField) : ExtensionArray := fun _ => J

theorem measurable_diagonalCopies : Measurable diagonalCopies :=
  measurable_pi_iff.mpr fun _ => measurable_id

def diagonalKernel (U : Window) : Kernel (S10.LocalAuxiliaryField U) ExtensionArray :=
  (S10.exteriorKernel U).map diagonalCopies

theorem diagonalKernel_marginals (U : Window) :
    ConditionalMarginals U (diagonalKernel U) := by
  intro n
  filter_upwards [] with x
  rw [diagonalKernel, Kernel.map_apply _ measurable_diagonalCopies,
    Measure.map_map (measurable_pi_apply n) measurable_diagonalCopies]
  exact Measure.map_id

theorem conditionalMarginals_nonempty (U : Window) :
    ∃ κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray,
      ConditionalMarginals U κ := ⟨diagonalKernel U, diagonalKernel_marginals U⟩

theorem conditional_localField (U : Window)
    (κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray)
    (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U),
      ∀ᵐ J ∂κ x, ∀ s, S10.localField U (J s) = x := by
  filter_upwards [exteriorKernel_fiber U, ae_all_iff.mpr hκ] with x hx hm
  apply ae_all_iff.mpr
  intro s
  have hx' : ∀ᵐ Y ∂(κ x).map (fun a => a s), localField U Y = x := by
    rwa [hm s]
  exact ae_of_ae_map (measurable_pi_apply s).aemeasurable hx'

/-- Individual conditional marginals force probability mass one almost
everywhere, even though the definition permits arbitrary junk off that set. -/
theorem conditional_probability (U : Window)
    (κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray)
    (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U), IsProbabilityMeasure (κ x) := by
  have hk : S10.IsExteriorKernel U (S10.exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (S10.exteriorKernel U) := hk.1
  filter_upwards [hκ 0] with x hx
  apply (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_apply 0).aemeasurable).mp
  rw [hx]
  infer_instance

end CriticalFK.P220
