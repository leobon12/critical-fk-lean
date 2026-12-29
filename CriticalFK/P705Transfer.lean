import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.SetAlgebra

/-! P705: conditional laws of one experiment read in another one, whose law has a density which the full input knows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P705

/-- Two Borel families of finite measures on a standard space agree on a Borel set. -/
theorem measurableSet_kernel_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    {κ η : A → Measure B} (hκ : Measurable κ) (hη : Measurable η) [∀ a, IsFiniteMeasure (κ a)] :
    MeasurableSet {a | κ a = η a} := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet B)
  have hC : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hg : ‹MeasurableSpace B› = MeasurableSpace.generateFrom C := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hCm : ∀ s ∈ C, MeasurableSet s := fun s hs => by
    rw [hg]
    exact MeasurableSpace.measurableSet_generateFrom hs
  have he : {a | κ a = η a} = {a | κ a univ = η a univ} ∩ ⋂ s ∈ C, {a | κ a s = η a s} := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine ⟨fun h => ⟨by rw [h], fun s _ => by rw [h]⟩, fun h => ?_⟩
    exact ext_of_generate_finite C hg (fun s hs t ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht) h.2 h.1
  rw [he]
  refine (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ)
    ((Measure.measurable_coe MeasurableSet.univ).comp hη)).inter
      (MeasurableSet.biInter hC fun s hs => ?_)
  exact measurableSet_eq_fun ((Measure.measurable_coe (hCm s hs)).comp hκ)
    ((Measure.measurable_coe (hCm s hs)).comp hη)

/-- Let S be the law of a full experiment with input V and output Z whose kernel given V is a function of F ∘ V.
If (F',Z') under μ has the law of (F ∘ V,Z) under S with a density w ∘ V, both kernels given the fields agree. -/
theorem condDistrib_transfer {A B V F Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V]
    [MeasurableSpace F] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {S : Measure A} [IsFiniteMeasure S] {μ : Measure B} [IsFiniteMeasure μ]
    {v : A → V} (hv : AEMeasurable v S) {Z : A → Y} (hZ : AEMeasurable Z S) {f : V → F} (hf : Measurable f)
    {f' : B → F} (hf' : AEMeasurable f' μ) {Z' : B → Y} (hZ' : AEMeasurable Z' μ)
    {w : V → ℝ≥0∞} (hw : Measurable w)
    (hk : ∀ᵐ a ∂S, condDistrib Z v S (v a) = condDistrib Z (f ∘ v) S (f (v a)))
    (hl : μ.map (fun b => (f' b,Z' b)) = ((S.map fun a => (v a,Z a)).withDensity fun q => w q.1).map
      (Prod.map f id)) :
    condDistrib Z' f' μ =ᵐ[μ.map f'] condDistrib Z (f ∘ v) S := by
  set k := condDistrib Z (f ∘ v) S with hkdef
  refine condDistrib_ae_eq_of_measure_eq_compProd hf' hZ' ?_
  have hj : S.map (fun a => (v a,Z a)) = S.map v ⊗ₘ k.comap f hf := by
    rw [← compProd_map_condDistrib hv hZ]
    refine Measure.compProd_congr ?_
    have hs : MeasurableSet {x | condDistrib Z v S x = k.comap f hf x} :=
      measurableSet_kernel_eq (condDistrib Z v S).measurable (k.comap f hf).measurable
    exact (ae_map_iff hv hs).2 hk
  have h1 : (S.map fun a => (v a,Z a)).withDensity (fun q => w q.1) =
      (S.map v).withDensity w ⊗ₘ k.comap f hf := by
    rw [hj]
    ext s hs
    have h0 : Measurable (s.indicator fun q : V × Y => w q.1) := (hw.comp measurable_fst).indicator hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.lintegral_compProd h0, Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr fun x => ?_
    have h2 : (fun y => s.indicator (fun q : V × Y => w q.1) (x,y)) =
        (Prod.mk x ⁻¹' s).indicator fun _ => w x := by
      funext y
      by_cases h : (x,y) ∈ s <;> simp [indicator, h]
    rw [h2, lintegral_indicator_const (measurable_prodMk_left hs)]
    rfl
  have h3 (ν : Measure V) [SFinite ν] : (ν ⊗ₘ k.comap f hf).map (Prod.map f id) = ν.map f ⊗ₘ k := by
    ext s hs
    rw [Measure.map_apply (hf.prodMap measurable_id) hs, Measure.compProd_apply ((hf.prodMap measurable_id) hs),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
    rfl
  rw [h1, h3] at hl
  have h4 : μ.map f' = ((S.map v).withDensity w).map f := by
    have h5 := congrArg (Measure.map Prod.fst) hl
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hf'.prodMk hZ'),
      ← Measure.fst, Measure.fst_compProd] at h5
  rw [hl, h4]

/-- Statements about the input hold for every coupling whose first marginal dominates the law of the input. -/
theorem ae_of_coupling {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure A} {Q : Measure (A × B)}
    (h : ν ≪ Q.map Prod.fst) {p : A → Prop} (hp : MeasurableSet {a | p a}) (hq : ∀ᵐ q ∂Q, p q.1) : ∀ᵐ a ∂ν, p a :=
  h.ae_le ((ae_map_iff measurable_fst.aemeasurable hp).2 hq)

end CriticalFK.P705
