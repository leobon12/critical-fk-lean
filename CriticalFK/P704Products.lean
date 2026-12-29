import CriticalFK.P704Reduce
import CriticalFK.P361Product

/-! P704. Tools for P8.7: the product rule passes to the law of a readout; finitely many balls lie in one compact set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-- "At almost every sample the product rule holds for all events" passes to the law of a readout. -/
theorem products_of_map {Ω F Y : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) {f : Ω → F} (hf : AEMeasurable f μ) (K : Kernel F (ℕ → Y))
    [IsMarkovKernel K] (separated : Finset ℕ → Prop)
    (h : ∀ᵐ ω ∂μ, ∀ s : Finset ℕ, separated s → ∀ B : ℕ → Set Y, (∀ i, MeasurableSet (B i)) →
      K (f ω) {z | ∀ i ∈ s, z i ∈ B i} = ∏ i ∈ s, K (f ω) {z | z i ∈ B i}) :
    ∀ᵐ x ∂μ.map f, ∀ s : Finset ℕ, separated s → ∀ B : ℕ → Set Y, (∀ i, MeasurableSet (B i)) →
      K x {z | ∀ i ∈ s, z i ∈ B i} = ∏ i ∈ s, K x {z | z i ∈ B i} := by
  let D := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
  have hDc : D.Countable :=
    countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet)
  have hDa : IsSetAlgebra D := isSetAlgebra_generateSetAlgebra
  have hDg : MeasurableSpace.generateFrom D = ‹MeasurableSpace Y› := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hDm : ∀ t ∈ D, MeasurableSet t := fun t ht => by
    rw [← hDg]; exact MeasurableSpace.measurableSet_generateFrom ht
  have : Countable D := hDc.to_subtype
  have hc : ∀ᵐ x ∂μ.map f, ∀ s : Finset ℕ, separated s → ∀ B : s → D,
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
    rw [ae_map_iff hf m2]
    filter_upwards [h] with ω hω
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
  exact P361.product_of_countable hDg hDa.isSetRing.isSetSemiring.isPiSystem hDa.univ_mem _ s
    (hx s hs) B hB

theorem supportCoordinate_mono {B K : Set ℂ} (h : B ⊆ K) (q : ℕ) :
    supportCoordinate K (supportCoordinate B q) = supportCoordinate B q ∨ ¬ testSupport q ⊆ B := by
  by_cases hq : testSupport q ⊆ B
  · left
    rw [supportCoordinate_exact B q hq, supportCoordinate_exact K q (hq.trans h)]
  · exact .inr hq

theorem supportCoordinate_empty (K : Set ℂ) : supportCoordinate K emptyTestIndex = emptyTestIndex := by
  unfold supportCoordinate; split_ifs <;> rfl

theorem supportCoordinate_comp {B K : Set ℂ} (h : B ⊆ K) (q : ℕ) :
    supportCoordinate K (supportCoordinate B q) = supportCoordinate B q := by
  rcases supportCoordinate_mono h q with e | e
  · exact e
  · rw [show supportCoordinate B q = emptyTestIndex from ite_eq_right e, supportCoordinate_empty]

theorem restrictProfiles_comp {B K : Set ℂ} (h : B ⊆ K) (v : SurfaceProfiles) :
    restrictProfiles B (restrictProfiles K v) = restrictProfiles B v := by
  funext a q
  exact congrArg (v a) (supportCoordinate_comp h q)

/-- The coordinates in s, the others replaced by a constant. -/
def keep (s : Finset ℕ) (z : ℕ → SurfaceProfiles) : ℕ → SurfaceProfiles := fun i => if i ∈ s then z i else fun _ _ => 0

theorem keep_measurable (s : Finset ℕ) : Measurable (keep s) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ s
  · simpa [keep, h] using measurable_pi_apply (X := fun _ : ℕ => SurfaceProfiles) i
  · simp [keep, h]

theorem keep_event (s : Finset ℕ) (A : ℕ → Set SurfaceProfiles) (t : Finset ℕ) (ht : t ⊆ s) :
    keep s ⁻¹' {z | ∀ i ∈ t, z i ∈ A i} = {z | ∀ i ∈ t, z i ∈ A i} := by
  ext z
  refine forall₂_congr fun i hi => ?_
  simp [keep, ht hi]

theorem protectedBall_compact (i : ℕ) : IsCompact (protectedBall i) := isCompact_closedBall _ _

end CriticalFK.P704
