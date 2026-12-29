import CriticalFK.P84Area
import Mathlib.Probability.Independence.Basic

/-! The flag area and the iid distinct-triple law, without using the unfinished
probability and atomlessness assertions in ST1. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open ST1

instance flagSphere_compact {n : ℕ+} (σ : Rotation n) : CompactSpace (FlagSphere σ) :=
  Quotient.compactSpace

instance flagSphere_secondCountable {n : ℕ+} (σ : Rotation n) :
    SecondCountableTopology (FlagSphere σ) := by
  have hc : Continuous (P70.sphereSeparatingMap σ) :=
    (continuous_snd.quotient_lift _).prodMk
      (continuous_pi fun I => continuous_pi fun c => P70.continuous_sphereFeature σ I c)
  exact (hc.isClosedEmbedding (P70.sphereSeparatingMap_injective σ)).isEmbedding.secondCountableTopology

instance flagArea_probability {n : ℕ+} (σ : Rotation n) : IsProbabilityMeasure (area σ) := by
  refine ⟨?_⟩
  rw [P84.area_apply σ MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ,
    P84.flag_card, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

instance triangleArea_noAtoms : NullSingletonClass triangleArea := by
  constructor
  intro p
  rw [P84.triangleArea_apply, image_singleton, measure_singleton, mul_zero]

instance flagArea_noAtoms {n : ℕ+} (σ : Rotation n) : NullSingletonClass (area σ) := by
  have := P70.flagSphere_t2 σ
  constructor
  intro x
  rw [P84.area_apply σ (measurableSet_singleton x), Finset.sum_eq_zero, mul_zero]
  intro t _
  apply measure_mono_null (t := {barycentricProjection σ x})
  · intro p hp
    exact congrArg (barycentricProjection σ) hp
  · exact measure_singleton _

/-- Finitely many independent samples of a diffuse law are distinct. -/
theorem pi_injective_ae {I X : Type*} [Fintype I] [MeasurableSpace X]
    [MeasurableEq X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p ∂Measure.pi (fun _ : I => μ), Function.Injective p := by
  have hdiag : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    apply ae_of_all
    intro x
    rw [ae_iff]
    simpa [eq_comm] using (measure_singleton x : μ {x} = 0)
  have hi : iIndepFun (fun i : I => fun p : I → X => p i)
      (Measure.pi fun _ : I => μ) := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  change ∀ᵐ p ∂Measure.pi (fun _ : I => μ), ∀ i j, p i = p j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ => hij
  · have hm := (hi.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval (fun _ : I => μ) i).map_eq,
      (measurePreserving_eval (fun _ : I => μ) j).map_eq] at hm
    have hp := ae_of_ae_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable (hm.symm ▸ hdiag)
    exact hp.mono fun p hp h => (hp h).elim

theorem markTriple_measurableSet {n : ℕ+} (σ : Rotation n) :
    MeasurableSet {p : Fin 3 → FlagSphere σ | Function.Injective p} := by
  have := P70.flagSphere_t2 σ
  simp only [Function.Injective, ofPred_forall, imp_iff_not_or, ofPred_or]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.union
      (MeasurableSet.const _))

theorem markProduct_distinct {n : ℕ+} (σ : Rotation n) :
    ∀ᵐ p ∂markProduct σ, Function.Injective p := by
  have := P70.flagSphere_t2 σ
  exact pi_injective_ae (area σ)

instance markMeasure_probability {n : ℕ+} (σ : Rotation n) :
    IsProbabilityMeasure (markMeasure σ) := by
  have : IsProbabilityMeasure (markProduct σ) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin 3 => area σ)))
  apply (MeasurableEmbedding.subtype_coe (markTriple_measurableSet σ)).isProbabilityMeasure_comap
  exact (markProduct_distinct σ).mono fun p hp => ⟨⟨p, hp⟩, rfl⟩

#print axioms flagArea_probability
#print axioms markMeasure_probability
end CriticalFK.P191
