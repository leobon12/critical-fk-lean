import CriticalFK.S16StatementsSampling

/-! Product assembly used in P8.7, pp. 151-153. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P361
open S16

/-- The product identities on a countable algebra give all of them. -/
lemma product_of_countable {Y : Type*} [MeasurableSpace Y] {D : Set (Set Y)}
    (hD : MeasurableSpace.generateFrom D = ‹MeasurableSpace Y›) (hpi : IsPiSystem D)
    (hu : univ ∈ D) (m : Measure (ℕ → Y)) [IsFiniteMeasure m] (s : Finset ℕ)
    (h : ∀ B : s → D, m {z | ∀ i : s, z i ∈ (B i : Set Y)} =
      ∏ i : s, m {z | z i ∈ (B i : Set Y)})
    (A : ℕ → Set Y) (hA : ∀ i, MeasurableSet (A i)) :
    m {z | ∀ i ∈ s, z i ∈ A i} = ∏ i ∈ s, m {z | z i ∈ A i} := by
  have hr : Measurable fun (z : ℕ → Y) (i : s) => z i := by fun_prop
  have hDm : ∀ t ∈ D, MeasurableSet t := fun t ht => by
    rw [← hD]; exact MeasurableSpace.measurableSet_generateFrom ht
  have h1 : Measure.pi (fun i : s => m.map fun z => z i) =
      m.map (fun (z : ℕ → Y) (i : s) => z i) := by
    refine Measure.pi_eq_generateFrom (C := fun _ => D) (fun _ => hD) (fun _ => hpi)
      (fun i => ⟨fun _ => univ, fun _ => hu, fun _ => measure_lt_top _ _, iUnion_const _⟩) ?_
    intro B hB
    rw [Measure.map_apply hr (MeasurableSet.univ_pi fun i => hDm _ (hB i))]
    simp_rw [fun i : s => Measure.map_apply (μ := m) (measurable_pi_apply (i : ℕ)) (hDm _ (hB i))]
    have := h fun i => ⟨B i, hB i⟩
    simpa [Set.pi, preimage] using this
  have h2 := congrArg (fun M : Measure (s → Y) => M (univ.pi fun i => A i)) h1
  simp only [Measure.pi_pi] at h2
  rw [Measure.map_apply hr (MeasurableSet.univ_pi fun i => hA i)] at h2
  simp_rw [fun i : s => Measure.map_apply (μ := m) (measurable_pi_apply (i : ℕ)) (hA i)] at h2
  rw [Finset.prod_coe_sort s (fun i => m ((fun z : ℕ → Y => z i) ⁻¹' A i))] at h2
  simpa [Set.pi, preimage] using h2.symm

theorem ProductRemoval_of : CriticalFK.S16.ProductRemoval := by
  intro Ω F Y A _ _ _ _ _ _ P _ f z a separated hf hz ha hk hp
  set K := condDistrib z f P with hK
  have hfa : Measurable fun ω => (f ω, a ω) := hf.prodMk ha
  have hjoint : ∀ᵐ p ∂P.map (fun ω => (f ω, a ω)), ∀ s : Finset ℕ, separated s →
      ∀ B : ℕ → Set Y, (∀ i, MeasurableSet (B i)) →
        K p.1 {z | ∀ i ∈ s, z i ∈ B i} = ∏ i ∈ s, K p.1 {z | z i ∈ B i} := by
    filter_upwards [hk, hp] with p h1 h2
    rw [Kernel.prodMkRight_apply] at h1
    rw [← h1]
    exact h2
  let D := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
  have hDc : D.Countable :=
    countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet)
  have hDa : IsSetAlgebra D := isSetAlgebra_generateSetAlgebra
  have hDg : MeasurableSpace.generateFrom D = ‹MeasurableSpace Y› := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hDm : ∀ t ∈ D, MeasurableSet t := fun t ht => by
    rw [← hDg]; exact MeasurableSpace.measurableSet_generateFrom ht
  have : Countable D := hDc.to_subtype
  have hc : ∀ᵐ x ∂P.map f, ∀ s : Finset ℕ, separated s → ∀ B : s → D,
      K x {z | ∀ i : s, z i ∈ (B i : Set Y)} = ∏ i : s, K x {z | z i ∈ (B i : Set Y)} := by
    simp only [ae_all_iff]
    intro s hs B
    have m0 : ∀ i : s, MeasurableSet {z : ℕ → Y | z i ∈ (B i : Set Y)} := fun i =>
      measurable_pi_apply (i : ℕ) (hDm _ (B i).2)
    have m1 : MeasurableSet {z : ℕ → Y | ∀ i : s, z i ∈ (B i : Set Y)} := by
      rw [ofPred_forall]; exact MeasurableSet.iInter m0
    have m2 : MeasurableSet {x | K x {z | ∀ i : s, z i ∈ (B i : Set Y)} =
        ∏ i : s, K x {z | z i ∈ (B i : Set Y)}} :=
      measurableSet_eq_fun (Kernel.measurable_coe K m1)
        (Finset.measurable_prod _ fun i _ => Kernel.measurable_coe K (m0 i))
    rw [ae_map_iff hf.aemeasurable m2]
    filter_upwards [ae_of_ae_map hfa.aemeasurable hjoint] with ω hω
    have h1 := hω s hs (fun i => if h : i ∈ s then (B ⟨i, h⟩ : Set Y) else univ) (fun i => by
      split_ifs with h
      · exact hDm _ (B ⟨i, h⟩).2
      · exact MeasurableSet.univ)
    rw [← Finset.prod_coe_sort s] at h1
    have h2 : {z : ℕ → Y | ∀ i ∈ s, z i ∈ (if h : i ∈ s then (B ⟨i, h⟩ : Set Y) else univ)} =
        {z | ∀ i : s, z i ∈ (B i : Set Y)} := by
      ext z
      constructor
      · intro h i
        simpa [i.2] using h i i.2
      · intro h i hi
        simpa [hi] using h ⟨i, hi⟩
    rw [h2] at h1
    simpa using h1
  filter_upwards [hc] with x hx s hs B hB
  exact product_of_countable hDg hDa.isSetRing.isSetSemiring.isPiSystem hDa.univ_mem _ s
    (hx s hs) B hB

end CriticalFK.P361

#print axioms CriticalFK.P361.ProductRemoval_of
