import CriticalFK.P1210Fibre

/-! Conditional independence given a sigma-algebra which contains the
conditioning record passes to almost every fibre. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace CriticalFK.P1210

/-- Countably many conditional probabilities keep their versions on almost every fibre. -/
theorem condProb_fibre {Ω : Type} (m 𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → Measure Ω} (hκ : Fibres m P κ)
    (hm : m ≤ 𝒢) (h𝒢 : 𝒢 ≤ mΩ) (hc : @MeasurableSpace.CountablyGenerated Ω 𝒢)
    {ι : Type} [Countable ι] (E : ι → Set Ω) (hE : ∀ j, MeasurableSet (E j)) :
    ∀ᵐ x ∂P, ∀ j, P⟦E j | 𝒢⟧ =ᵐ[κ x] (κ x)⟦E j | 𝒢⟧ := by
  let f : ι → Ω → ℝ := fun j => P⟦E j | 𝒢⟧
  let e : ι → Ω → ℝ := fun j => (E j).indicator fun _ => (1 : ℝ)
  have hf : ∀ j, StronglyMeasurable[𝒢] (f j) := fun j => stronglyMeasurable_condExp
  have he : ∀ j, Measurable (e j) := fun j => measurable_const.indicator (hE j)
  have he1 : ∀ j y, |e j y| ≤ 1 := fun j y => by
    by_cases h : y ∈ E j <;> simp [e, h]
  have hb : ∀ᵐ y ∂P, ∀ j, |f j y| ≤ 1 := ae_all_iff.2 fun j => by
    simpa using ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢) (μ := P) (R := (1 : ℝ)) (f := e j)
      (ae_of_all _ (he1 j))
  have hfi : ∀ Q : Measure Ω, IsProbabilityMeasure Q → (∀ᵐ y ∂Q, ∀ j, |f j y| ≤ 1) →
      ∀ j, Integrable (f j) Q := fun Q _ h j =>
    Integrable.of_bound ((hf j).mono h𝒢).aestronglyMeasurable 1 (h.mono fun y hy => hy j)
  have hei : ∀ Q : Measure Ω, IsProbabilityMeasure Q → ∀ j, Integrable (e j) Q := fun Q _ j =>
    Integrable.of_bound (he j).aestronglyMeasurable 1 (ae_of_all _ (he1 j))
  have hP := hfi P inferInstance hb
  let F : ι → Ω → ℂ := fun j y => ((f j y - e j y : ℝ) : ℂ)
  have h1 := hκ.integral 𝒢 hm h𝒢 hc ι univ (@MeasurableSet.univ _ 𝒢) F
    (fun j => ((hP j).sub (hei P inferInstance j)).ofReal)
    (by
      filter_upwards [hκ.ae _ hb] with x hx j
      exact ((hfi _ (hκ.prob x) hx j).sub (hei _ (hκ.prob x) j)).ofReal)
    (by
      intro j A hA _
      have h2 : ∫ y in A, f j y ∂P = ∫ y in A, e j y ∂P :=
        setIntegral_condExp h𝒢 (hei P inferInstance j) hA
      show ∫ y in A, ((f j y - e j y : ℝ) : ℂ) ∂P = 0
      rw [integral_complex_ofReal, integral_sub (hP j).integrableOn (hei P inferInstance j).integrableOn,
        h2, sub_self, Complex.ofReal_zero])
  filter_upwards [h1, hκ.ae _ hb] with x hx hbx j
  have := hκ.prob x
  have hfx := hfi _ this hbx j
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 (hei _ this j)
    (fun _ _ _ => hfx.integrableOn) (fun A hA _ => ?_) (hf j).aestronglyMeasurable
  have h3 : ∫ y in A, ((f j y - e j y : ℝ) : ℂ) ∂κ x = 0 := hx A hA (subset_univ _) j
  rw [integral_complex_ofReal, integral_sub hfx.integrableOn (hei _ this j).integrableOn,
    Complex.ofReal_eq_zero, sub_eq_zero] at h3
  exact h3

/-- A countable pi-system of a countably generated sigma-algebra. -/
theorem exists_pi {Ω : Type} (m : MeasurableSpace Ω)
    (hc : @MeasurableSpace.CountablyGenerated Ω m) :
    ∃ S : Set (Set Ω), S.Countable ∧ IsPiSystem S ∧ m = MeasurableSpace.generateFrom S := by
  obtain ⟨S, hS, hSm⟩ := hc.isCountablyGenerated
  exact ⟨generateSetAlgebra S, countable_generateSetAlgebra hS,
    isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem, by
      rw [generateFrom_generateSetAlgebra_eq, hSm]⟩

/-- **Conditional independence on the fibres.** -/
theorem condIndep_fibre {Ω : Type} (m 𝒢 𝒜 ℬ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → Measure Ω}
    (hκ : Fibres m P κ) (hm : m ≤ 𝒢) (h𝒢 : 𝒢 ≤ mΩ) (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ)
    (cG : @MeasurableSpace.CountablyGenerated Ω 𝒢) (cA : @MeasurableSpace.CountablyGenerated Ω 𝒜)
    (cB : @MeasurableSpace.CountablyGenerated Ω ℬ) (h : LQGMetric.CondIndepEv 𝒢 𝒜 ℬ P) :
    ∀ᵐ x ∂P, LQGMetric.CondIndepEv 𝒢 𝒜 ℬ (κ x) := by
  obtain ⟨S, hS, hSp, hSg⟩ := exists_pi 𝒜 cA
  obtain ⟨T, hT, hTp, hTg⟩ := exists_pi ℬ cB
  have hSm : ∀ s ∈ S, MeasurableSet[𝒜] s := fun s hs => by
    rw [hSg]; exact MeasurableSpace.measurableSet_generateFrom hs
  have hTm : ∀ t ∈ T, MeasurableSet[ℬ] t := fun t ht => by
    rw [hTg]; exact MeasurableSpace.measurableSet_generateFrom ht
  have := hS.to_subtype
  have := hT.to_subtype
  have h1 := condProb_fibre m 𝒢 hκ hm h𝒢 cG (fun s : S => (s : Set Ω))
    fun s => h𝒜 _ (hSm s s.2)
  have h2 := condProb_fibre m 𝒢 hκ hm h𝒢 cG (fun t : T => (t : Set Ω))
    fun t => hℬ _ (hTm t t.2)
  have h3 := condProb_fibre m 𝒢 hκ hm h𝒢 cG (fun q : S × T => (q.1 : Set Ω) ∩ q.2)
    fun q => (h𝒜 _ (hSm q.1 q.1.2)).inter (hℬ _ (hTm q.2 q.2.2))
  have h4 := hκ.ae _ (ae_all_iff.2 fun q : S × T =>
    h q.1 q.2 (hSm q.1 q.1.2) (hTm q.2 q.2.2))
  filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
  have := hκ.prob x
  refine (LQGMetric.condIndep_iff_condIndepEv h𝒢 h𝒜 hℬ).1 ?_
  refine CondIndepSets.condIndep h𝒜 hℬ hSp hTp hSg hTg ?_
  refine (condIndepSets_iff 𝒢 h𝒢 S T (fun s hs => h𝒜 _ (hSm s hs))
    (fun t ht => hℬ _ (hTm t ht)) (κ x)).2 fun s t hs ht => ?_
  filter_upwards [h1 ⟨s, hs⟩, h2 ⟨t, ht⟩, h3 (⟨s, hs⟩, ⟨t, ht⟩),
    (ae_all_iff.1 h4) (⟨s, hs⟩, ⟨t, ht⟩)] with y a1 a2 a3 a4
  rw [Pi.mul_apply, ← a1, ← a2, ← a3, a4, Pi.mul_apply]

end CriticalFK.P1210
