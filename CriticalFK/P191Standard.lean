import CriticalFK.P191MarkedBundle
import CriticalFK.P191AreaMarks
import CriticalFK.P189Borel
import CriticalFK.S09DefsCouplings

/-! Equality is measurable on the spaces of the marked comparison. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P191
open S09

theorem eq_of_injective {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {f : X → Y} (hf : Measurable f) (hi : Function.Injective f) : MeasurableEq X := by
  constructor
  have h := measurableSet_eq_fun (hf.comp (measurable_fst (α := X) (β := X)))
    (hf.comp (measurable_snd (α := X) (β := X)))
  convert h using 1
  ext p
  exact hi.eq_iff.symm

theorem eq_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
    [MeasurableEq Y] : MeasurableEq (X × Y) := by
  constructor
  have h1 : Measurable (fun p : (X × Y) × (X × Y) => p.1.1) := by fun_prop
  have h2 : Measurable (fun p : (X × Y) × (X × Y) => p.2.1) := by fun_prop
  have h3 : Measurable (fun p : (X × Y) × (X × Y) => p.1.2) := by fun_prop
  have h4 : Measurable (fun p : (X × Y) × (X × Y) => p.2.2) := by fun_prop
  convert (measurableSet_eq_fun h1 h2).inter (measurableSet_eq_fun h3 h4) using 1
  ext p
  exact Prod.ext_iff

theorem eq_seq {X : Type*} [MeasurableSpace X] [MeasurableEq X] : MeasurableEq (ℕ → X) := by
  constructor
  have h := MeasurableSet.iInter fun n : ℕ => measurableSet_eq_fun
    ((measurable_pi_apply n).comp (measurable_fst (α := ℕ → X) (β := ℕ → X)))
    ((measurable_pi_apply n).comp (measurable_snd (α := ℕ → X) (β := ℕ → X)))
  convert h using 1
  ext p
  simp only [mem_diagonal_iff, mem_iInter, mem_ofPred_eq]
  exact funext_iff

theorem eq_sigma {I : Type*} [Countable I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, MeasurableEq (E i)] : MeasurableEq (Σ i, E i) := by
  constructor
  have e : diagonal (Σ i, E i) = ⋃ i, Prod.map (Sigma.mk i) (Sigma.mk i) '' diagonal (E i) := by
    ext ⟨⟨i, x⟩, y⟩
    simp only [mem_diagonal_iff, mem_iUnion, mem_image, Prod.exists]
    constructor
    · rintro rfl
      exact ⟨i, x, x, rfl, rfl⟩
    · rintro ⟨j, a, b, hab, h⟩
      obtain rfl : a = b := hab
      exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
  rw [e]
  refine MeasurableSet.iUnion fun i => ?_
  have hm : MeasurableEmbedding (Sigma.mk i : E i → Σ i, E i) := by
    refine ⟨sigma_mk_injective, measurable_sigma_in i, fun s hs => ?_⟩
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases h : i = j
    · subst h
      rwa [preimage_image_eq _ sigma_mk_injective]
    · rw [preimage_image_sigmaMk_of_ne (Ne.symm h)]
      exact MeasurableSet.empty
  exact (hm.prodMap hm).measurableSet_image.2 measurableSet_diagonal

instance flagSphere_eq {n : ℕ+} (σ : ST1.Rotation n) : MeasurableEq (ST1.FlagSphere σ) := by
  have := P70.flagSphere_t2 σ
  infer_instance

theorem sample_eq : MeasurableEq FiniteSample := by
  have (n : ℕ+) (c : ST1.F n) : MeasurableEq (ST1.MarkTriple (ST1.representative c).1.val) := by
    have h : MeasurableEq (Fin 3 → ST1.FlagSphere (ST1.representative c).1.val) := by
      have := P70.flagSphere_t2 (ST1.representative c).1.val
      infer_instance
    exact eq_of_injective measurable_subtype_coe Subtype.val_injective
  have (n : ℕ+) : MeasurableEq (ST1.Sample n) := eq_sigma
  exact eq_sigma

theorem marked_eq : MeasurableEq FiniteMarked := by
  have := sample_eq
  have : MeasurableEq (FiniteSample × ((Σ n : ℕ+, ST1.F n) × ℕ × Bool × Bool × Bool)) := eq_prod
  have h0 : Measurable (fun x : S09.FiniteMarked =>
      (x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)) := comap_measurable _
  refine eq_of_injective (f := fun x : FiniteMarked => (x.1, discreteCode x))
    ((measurable_fst.comp h0).prodMk discreteCode_measurable) ?_
  rintro ⟨x, i, b⟩ ⟨x', i', b'⟩ e
  simp only [discreteCode, Prod.mk.injEq] at e
  obtain ⟨rfl, -, e1, e2, e3, rfl⟩ := e
  have hi : i = i' := by
    rw [← i.out_eq, ← i'.out_eq]
    exact congrArg _ (Prod.ext (Prod.ext (Fin.ext e1) e2) e3)
  rw [hi]

theorem coupling_eq : MeasurableEq ((ℕ → FiniteMarked) × SphereMarked) := by
  have := marked_eq
  have : MeasurableEq (ℕ → FiniteMarked) := eq_seq
  have := P189.state_standard
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have : MeasurableEq SphereMarked := inferInstance
  exact eq_prod

#print axioms coupling_eq
end CriticalFK.P191
