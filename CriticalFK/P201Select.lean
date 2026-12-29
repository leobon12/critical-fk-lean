import InteractingSLE.Spec.Exist.Param12LimitGiry
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-! P201: a Borel relation which has exactly one solution among probability laws gives a kernel
(Lusin and Souslin), and laws on graphs give the function, jointly measurable in the parameter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace CriticalFK.P201

/-- The unique law is a measurable function of the parameter. -/
theorem exists_sel {T Z : Type} [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {S : Set T} (hS : MeasurableSet S)
    {Rel : Set (T × ProbabilityMeasure Z)} (hR : MeasurableSet Rel)
    (h1 : ∀ t ∈ S, ∃ ν, (t, ν) ∈ Rel)
    (h2 : ∀ t ∈ S, ∀ ν ν', (t, ν) ∈ Rel → (t, ν') ∈ Rel → ν = ν') :
    ∃ K : Kernel T Z, IsMarkovKernel K ∧ ∀ t ∈ S, ∀ ν, (t, ν) ∈ Rel → K t = ν := by
  have : StandardBorelSpace (ProbabilityMeasure Z) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  obtain ⟨z0⟩ := ‹Nonempty Z›
  set d : ProbabilityMeasure Z := ⟨Measure.dirac z0, inferInstance⟩
  set g : T → ProbabilityMeasure Z := fun t => if h : t ∈ S then (h1 t h).choose else d with hg
  have hg1 : ∀ t ∈ S, (t, g t) ∈ Rel := fun t ht => by
    rw [hg]; simp only [ht, dite_true]; exact (h1 t ht).choose_spec
  have hgm : Measurable g := by
    intro B hB
    have hG : MeasurableSet (Rel ∩ (S ×ˢ B)) := hR.inter (hS.prod hB)
    have hinj : InjOn (Prod.fst : T × ProbabilityMeasure Z → T) (Rel ∩ (S ×ˢ B)) := by
      rintro ⟨t, ν⟩ h ⟨t', ν'⟩ h' (rfl : t = t')
      rw [h2 t h.2.1 ν ν' h.1 h'.1]
    have hP := hG.image_of_measurable_injOn measurable_fst hinj
    have e : g ⁻¹' B = Prod.fst '' (Rel ∩ (S ×ˢ B)) ∪ (Sᶜ ∩ {_t | d ∈ B}) := by
      ext t
      by_cases ht : t ∈ S
      · simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_prod, mem_compl_iff, ht,
          not_true, false_and, or_false, Prod.exists, exists_eq_right, true_and, exists_and_right]
        constructor
        · intro h; exact ⟨g t, hg1 t ht, h⟩
        · rintro ⟨ν, h, h'⟩
          rwa [h2 t ht _ _ (hg1 t ht) h]
      · have hgt : g t = d := by rw [hg]; simp only [ht, dite_false]
        simp only [mem_preimage, hgt, mem_union, mem_image, mem_inter_iff, mem_prod, mem_compl_iff, ht,
          not_false_iff, true_and, mem_ofPred_eq, Prod.exists]
        constructor
        · exact Or.inr
        · rintro (⟨t', ν, ⟨-, h, -⟩, rfl⟩ | h)
          · exact absurd h ht
          · exact h
    rw [e]
    exact hP.union (hS.compl.inter (MeasurableSet.const _))
  refine ⟨⟨fun t => (g t : Measure Z), measurable_subtype_coe.comp hgm⟩, ⟨fun t => (g t).2⟩,
    fun t ht ν hν => ?_⟩
  show ((g t : ProbabilityMeasure Z) : Measure Z) = ν
  rw [h2 t ht _ _ (hg1 t ht) hν]

/-- The function whose graph carries the law, for all parameters at once. -/
theorem exists_graph {T X Y : Type} [MeasurableSpace T] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (K : Kernel T (X × Y)) [IsMarkovKernel K] :
    ∃ Φ : T × X → Y, Measurable Φ ∧ ∀ (t : T) (f : X → Y), Measurable f →
      (∀ᵐ z ∂K t, z.2 = f z.1) → ∀ᵐ z ∂K t, z.2 = Φ (t, z.1) := by
  set E : Y → ℝ := fun y => Real.arctan (embeddingReal Y y) with hE
  have hEm : Measurable E := Real.measurable_arctan.comp (measurable_embeddingReal Y)
  have hEi : Function.Injective E := Real.arctan_injective.comp
    (measurableEmbedding_embeddingReal Y).injective
  have hEe : MeasurableEmbedding E := hEm.measurableEmbedding hEi
  obtain ⟨y0⟩ := ‹Nonempty Y›
  have : Nonempty Y := ⟨y0⟩
  set j : ℝ → Y := Function.extend E id fun _ => y0
  have hj : Measurable j := hEe.measurable_extend measurable_id measurable_const
  have hjE : ∀ y, j (E y) = y := fun y => hEi.extend_apply _ _ y
  refine ⟨fun q => j (∫ y, E y ∂(K.condKernel q)), hj.comp
    (hEm.stronglyMeasurable.integral_kernel (κ := K.condKernel)).measurable, fun t f hf h => ?_⟩
  have hd : K t = (Kernel.fst K ⊗ₖ K.condKernel) t := by rw [K.disintegrate K.condKernel]
  have hs : MeasurableSet {z : X × Y | z.2 = f z.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have h1 : ∀ᵐ x ∂Kernel.fst K t, ∀ᵐ y ∂K.condKernel (t, x), y = f x := by
    rw [hd] at h
    exact Kernel.ae_ae_of_ae_compProd h
  have h2 : ∀ᵐ x ∂Kernel.fst K t, j (∫ y, E y ∂(K.condKernel (t, x))) = f x := by
    filter_upwards [h1] with x hx
    have : ∫ y, E y ∂(K.condKernel (t, x)) = E (f x) := by
      rw [integral_congr_ae (g := fun _ => E (f x)) (by filter_upwards [hx] with y hy; rw [hy])]
      simp
    rw [this, hjE]
  rw [Kernel.fst_apply] at h2
  have h3 := ae_of_ae_map measurable_fst.aemeasurable h2
  filter_upwards [h, h3] with z hz hz'
  rw [hz]; exact hz'.symm

end CriticalFK.P201
