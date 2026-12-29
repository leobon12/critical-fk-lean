import CriticalFK.S08StatementsCauchy
import IGBlueprint.Lib.N21_2Projective

/-! Countable consistency for the marked peeling words. The coordinate space
is standard Borel: its alphabet is countable with the discrete sigma algebra. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma countable_side : Countable Side := by
  refine Function.Injective.countable (f := fun a : Side => decide (a = .left)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

lemma countable_step : Countable Step := by
  have := countable_side
  refine Function.Injective.countable
    (f := fun s : Step => match s with
      | .bridge a j => ((a, Sum.inl j) : Side × (ℕ ⊕ List ℕ))
      | .face a r => (a, Sum.inr r)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Extension from consecutive finite initial marginals; no independence is
assumed, either within one word or between different words. -/
theorem peeling_projective
    (μ : (n : ℕ) → Measure (Fin n → PeelingSequence))
    (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (hc : ∀ n, (μ (n + 1)).map (fun x (i : Fin n) => x i.castSucc) = μ n) :
    ∃ Q : Measure (ℕ → PeelingSequence), IsProbabilityMeasure Q ∧
      ∀ n, Q.map (fun x (i : Fin n) => x i) = μ n := by
  have := countable_step
  have : StandardBorelSpace (Option Step) := inferInstance
  have : ∀ n, IsProbabilityMeasure (μ n) := hμ
  have : ∀ n, Nonempty (Fin n → PeelingSequence) := fun _ => ⟨fun _ _ => none⟩
  obtain ⟨ν, hν, hmarg, hcompat⟩ :=
    IGBlueprint.Lib.N21_2.exists_compatible_sequence μ
      (fun _ x i => x i.castSucc)
      (fun _ => Measurable.of_eval fun _ => measurable_pi_apply _) hc
  let read : (∀ n, Fin n → PeelingSequence) → ℕ → PeelingSequence :=
    fun x i => x (i + 1) (Fin.last i)
  have hr : Measurable read := Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have agree : ∀ x : ∀ n, Fin n → PeelingSequence,
      (∀ n, (fun i : Fin n => x (n + 1) i.castSucc) = x n) →
      ∀ n (i : Fin n), read x i = x n i := by
    intro x hx n i
    have he : ∀ n, ∀ j, ∀ h : j < n,
        x (j + 1) (Fin.last j) = x n ⟨j, h⟩ := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        intro j hj
        by_cases hjn : j < n
        · exact (ih j hjn).trans (congrFun (hx n) ⟨j, hjn⟩).symm
        · have : j = n := by omega
          subst j
          rfl
    exact he n i.val i.isLt
  have := hν
  refine ⟨ν.map read, inferInstance, fun n => ?_⟩
  rw [Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _) hr]
  rw [← hmarg n]
  apply Measure.map_congr
  filter_upwards [hcompat] with x hx
  exact funext fun i => agree x hx n i

#print axioms peeling_projective

end CriticalFK.P163
