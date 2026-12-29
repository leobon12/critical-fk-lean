import CriticalFK.P51NormalizedRestriction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51

/-- Attach a retained observation to a sample from a random measure. -/
def markedKernel {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] (M : X → Measure E) (x : Y × X) : Measure (Y × E) :=
  (M x.2).map (Prod.mk x.1)

theorem measurable_markedKernel {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E] {M : X → Measure E}
    (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) :
    Measurable (markedKernel (Y := Y) M) := by
  let κ : Kernel (Y × X) E := ⟨fun x => M x.2, hm.comp measurable_snd⟩
  letI : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun x => h1 x.2⟩
  convert ((Kernel.deterministic (Prod.fst : Y × X → Y) measurable_fst) ×ₖ κ).measurable using 1
  funext x
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  rfl

theorem bind_markedKernel_prod {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E]
    (P : Measure X) (R : Measure Y) [IsProbabilityMeasure P] [SFinite R]
    {M : X → Measure E} (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) :
    (R.prod P).bind (markedKernel M) = R.prod (P.bind M) := by
  haveI : IsFiniteMeasure (P.bind M) :=
    ⟨(bind_univ_le_one hm h1).trans_lt ENNReal.one_lt_top⟩
  have hk := measurable_markedKernel (Y := Y) hm h1
  ext A hA
  have he : Measurable (fun p : Y × X => markedKernel M p A) :=
    (Measure.measurable_coe hA).comp hk
  rw [Measure.bind_apply hA hk.aemeasurable,
    lintegral_prod (μ := R) (ν := P) _ he.aemeasurable, Measure.prod_apply hA]
  apply lintegral_congr
  intro y
  rw [Measure.bind_apply (measurable_prodMk_left hA) hm.aemeasurable]
  apply lintegral_congr
  intro x
  exact Measure.map_apply measurable_prodMk_left hA

/-- Retaining one joint observation is compatible with changing the base law
by absolute continuity and replacing an independent random measure by its mean. -/
theorem marked_mixture_ac {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E]
    (P : Measure X) (R : Measure Y) [IsProbabilityMeasure P] [SFinite R]
    {Q : Measure (Y × X)} {M : X → Measure E} {ν : Measure E} [SFinite ν]
    (hQ : Q ≪ R.prod P) (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1)
    (hmean : P.bind M ≪ ν) : Q.bind (markedKernel M) ≪ R.prod ν := by
  haveI : IsFiniteMeasure (P.bind M) :=
    ⟨(bind_univ_le_one hm h1).trans_lt ENNReal.one_lt_top⟩
  have hk := measurable_markedKernel (Y := Y) hm h1
  have h := bind_absolutelyContinuous hQ hk hk
    (ae_of_all Q fun _ => Measure.AbsolutelyContinuous.rfl)
  rw [bind_markedKernel_prod P R hm h1] at h
  exact h.trans (Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hmean)

/-- Product-null sets remain null for independent local samples together with
one retained joint observation, even after an absolutely continuous change of law. -/
theorem independent_observation_samples_ac {k : ℕ} {X : Fin k → Type} {Y E : Type}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] [MeasurableSpace E]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (R : Measure Y) [SFinite R] {Q : Measure (Y × (∀ i, X i))}
    (hQ : Q ≪ R.prod (Measure.pi P))
    (M : ∀ i, X i → Measure E) (hM : ∀ i, Measurable (M i))
    (K : Fin k → Set E) (hK : ∀ i, MeasurableSet (K i)) (ν : Measure E)
    [∀ i, IsFiniteMeasure (ν.restrict (K i))]
    (hnull : ∀ i N, MeasurableSet N → N ⊆ K i → ν N = 0 →
      ∀ᵐ x ∂P i, M i x N = 0) :
    Q.bind (markedKernel (fun x => Measure.pi
      (fun i => normalizedRestriction (M i (x i)) (K i)))) ≪
      R.prod (Measure.pi (fun i => ν.restrict (K i))) := by
  let A : ∀ i, X i → Measure E := fun i x => normalizedRestriction (M i x) (K i)
  have hA : ∀ i, Measurable (A i) :=
    fun i => measurable_normalizedRestriction (hM i) (hK i)
  have h1 : ∀ i x, A i x univ ≤ 1 := fun i x => normalizedRestriction_le_one _ _
  haveI (i : Fin k) (x : ∀ j, X j) : IsFiniteMeasure (A i (x i)) :=
    ⟨(h1 i (x i)).trans_lt ENNReal.one_lt_top⟩
  have hprod : Measurable (fun x : ∀ i, X i => Measure.pi (fun i => A i (x i))) :=
    measurable_piMeasures (X := ∀ i, X i) (M := fun i x => A i (x i))
      (fun i => (hA i).comp (measurable_pi_apply i))
  apply marked_mixture_ac (Measure.pi P) R hQ hprod
  · intro x
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => h1 i (x i)
  · exact independent_normalizedRestriction_ac P M hM K hK ν hnull

#print axioms bind_markedKernel_prod
#print axioms marked_mixture_ac
#print axioms independent_observation_samples_ac

end CriticalFK.P51
