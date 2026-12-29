import CriticalFK.P200Field
import CriticalFK.P206Coding
import CriticalFK.S10StatementsWalls

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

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

/-- Every sampled extension has the same retained local field, simultaneously
over the countable experiment. No statement about exceptional extensions is used. -/
theorem countableExtensions_localField {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (U : Window) {J : ℕ → Ω → AuxiliaryField}
    (hJ : CountableExtensions P U J) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, localField U (J m ω) = localField U (J n ω) := by
  let := localAuxiliary_standardBorel U
  have hK : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hK.1
  have hpair : ∀ᵐ x ∂(auxiliaryLaw.map (localField U)).compProd
      ((exteriorKernel U).prod (exteriorKernel U)),
      localField U x.2.1 = localField U x.2.2 := by
    apply (Measure.ae_compProd_iff
      (measurableSet_eq_fun ((P200.Aux.measurable_part U).comp measurable_snd.fst)
        ((P200.Aux.measurable_part U).comp measurable_snd.snd))).mpr
    filter_upwards [exteriorKernel_fiber U] with j hj
    rw [Kernel.prod_apply]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hj,
      Measure.quasiMeasurePreserving_snd.ae hj] with pair h₁ h₂
    exact h₁.trans h₂.symm
  apply ae_all_iff.mpr
  intro m
  apply ae_all_iff.mpr
  intro n
  by_cases hmn : m = n
  · subst n
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · have hmap := hpair
    rw [← hJ.2 m n hmn] at hmap
    exact ae_of_ae_map
      (((P200.Aux.measurable_part U).comp (hJ.1 m).1).prodMk
        ((hJ.1 m).1.prodMk (hJ.1 n).1)).aemeasurable hmap

/-- A collar-measurable observation is invariant in the countable extension
experiment. The observation can be a measure, and need not itself be measurable. -/
theorem countableExtensions_observation {Ω Y : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (U : Window) {J : ℕ → Ω → AuxiliaryField}
    (hJ : CountableExtensions P U J) (f : AuxiliaryField → Y)
    (g : LocalAuxiliaryField U → Y)
    (hg : ∀ᵐ x ∂auxiliaryLaw, f x = g (localField U x)) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, f (J m ω) = f (J n ω) := by
  have hf : ∀ᵐ ω ∂P, ∀ n : ℕ, f (J n ω) = g (localField U (J n ω)) := by
    apply ae_all_iff.mpr
    intro n
    have hn : ∀ᵐ x ∂P.map (J n), f x = g (localField U x) := by
      rw [(hJ.1 n).2]
      exact hg
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable hn
  filter_upwards [hf, countableExtensions_localField U hJ] with ω hf hlocal
  intro m n
  rw [hf m, hf n, hlocal m n]

/-- L6.2's two locality clauses give equality of the retained counting
intensities. Turning this into equality of local walls is a further step. -/
theorem resampled_intensities_of (hL : S10.L6_2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (U B : Window) (hB : CoordinateBall B) {J : ℕ → Ω → AuxiliaryField}
    (hJ : CountableExtensions P U J) (p : Bool) :
    (∀ᵐ ω ∂P, ∀ m n : ℕ,
      (arcIntensity p B (J m ω)).restrict {a | a.arc.trace ⊆ onSphere U} =
      (arcIntensity p B (J n ω)).restrict {a | a.arc.trace ⊆ onSphere U}) ∧
    ∀ᵐ ω ∂P, ∀ m n : ℕ,
      (loopIntensity p (J m ω)).restrict {W | W.loop.trace ⊆ onSphere U} =
      (loopIntensity p (J n ω)).restrict {W | W.loop.trace ⊆ onSphere U} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, harc, hloop, _⟩ := hL.1 p B hB
  obtain ⟨Ka, hKa⟩ := harc U
  obtain ⟨Kl, hKl⟩ := hloop U
  exact ⟨countableExtensions_observation U hJ _ Ka hKa,
    countableExtensions_observation U hJ _ Kl hKl⟩

end CriticalFK.P208
