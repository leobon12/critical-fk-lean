import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff
import CriticalFK.F08Definitions

/-! P596. Conditional laws only: neutral marks, and a payload which is drawn from the
input and the marks. `kernel_of_payload` is the common proof of both parts of Lemma 7.20. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P596

theorem restrict_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (θ : Measure A)
    [SFinite θ] (κ : Kernel A B) [IsSFiniteKernel κ] {S : Set A} (hS : MeasurableSet S) :
    (θ.restrict S) ⊗ₘ κ = (θ ⊗ₘ κ).restrict (Prod.fst ⁻¹' S) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.restrict_apply hs,
    Measure.compProd_apply (hs.inter (measurable_fst hS)), ← lintegral_indicator hS]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ S <;> simp [ha, preimage_inter, preimage_preimage]

section Marks
variable {Ω M X V : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace X]
  [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] (P : Measure Ω) [IsFiniteMeasure P]
  (ν : Measure M) [SFinite ν] {f : Ω → X} {v : Ω → V}

/-- Neutral marks: given (X, marks) the profiles have their law given X. -/
theorem marks_neutral (hf : AEMeasurable f P) (hv : AEMeasurable v P) :
    (P.prod ν).map (fun z => ((f z.1,z.2),v z.1)) =
      ((P.map f).prod ν) ⊗ₘ (condDistrib v f P).comap Prod.fst measurable_fst := by
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν))
  have h1 : AEMeasurable (fun z : Ω × M => ((f z.1,z.2),v z.1)) (P.prod ν) :=
    ((hf.comp_quasiMeasurePreserving hfst).prodMk measurable_snd.aemeasurable).prodMk
      (hv.comp_quasiMeasurePreserving hfst)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hG : Measurable fun q : X × V => ∫⁻ m, g ((q.1,m),q.2) ∂ν := by
    refine Measurable.lintegral_prod_right' (f := fun r : (X × V) × M => g ((r.1.1,r.2),r.1.2)) ?_
    fun_prop
  rw [lintegral_map' hg.aemeasurable h1, Measure.lintegral_compProd hg,
    lintegral_prod (fun z : Ω × M => g ((f z.1,z.2),v z.1)) (hg.comp_aemeasurable h1)]
  have h3 : Measurable fun p : X × M => ∫⁻ y, g (p,y) ∂(condDistrib v f P).comap Prod.fst measurable_fst p :=
    hg.lintegral_kernel_prod_right'
  rw [lintegral_prod _ h3.aemeasurable]
  have h4 : ∀ x, ∫⁻ m, ∫⁻ y, g ((x,m),y) ∂(condDistrib v f P) x ∂ν =
      ∫⁻ y, ∫⁻ m, g ((x,m),y) ∂ν ∂(condDistrib v f P) x := fun x =>
    lintegral_lintegral_swap (by
      have : Measurable fun q : M × V => g ((x,q.1),q.2) := by fun_prop
      exact this.aemeasurable)
  simp only [Kernel.comap_apply, h4]
  rw [← Measure.lintegral_compProd (μ := P.map f) (κ := condDistrib v f P) hG,
    compProd_map_condDistrib hf hv, lintegral_map' hG.aemeasurable (hf.prodMk hv)]

/-- A payload Y with law κ given (X, marks) on a chart event which reads (X, marks); on S'
the reading h of (X, marks, Y) is the reading j of the profiles. Then the conditional law
of j given X is the law of h under κ. -/
theorem kernel_of_payload {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSpace.CountablyGenerated W]
    (hf : AEMeasurable f P) (hv : AEMeasurable v P) {E : Set (Ω × M)}
    [IsFiniteMeasure ((P.prod ν).restrict E)] {S : Set (X × M)} (hS : MeasurableSet S)
    (hE : ∀ᵐ z ∂P.prod ν, z ∈ E ↔ (f z.1,z.2) ∈ S) (κ : Kernel (X × M) U) [IsMarkovKernel κ]
    {Y : Ω × M → U} (hY : AEMeasurable Y ((P.prod ν).restrict E))
    (hlaw : ((P.prod ν).restrict E).map (fun z => ((f z.1,z.2),Y z)) =
      (((P.prod ν).restrict E).map fun z => (f z.1,z.2)) ⊗ₘ κ)
    {h : (X × M) × U → W} (hh : Measurable h) {j : V → W} (hj : Measurable j)
    {S' : Set (X × M)} (hS' : MeasurableSet S')
    (hread : ∀ᵐ z ∂(P.prod ν).restrict E, (f z.1,z.2) ∈ S' → h ((f z.1,z.2),Y z) = j (v z.1)) :
    ∀ᵐ z ∂(P.prod ν).restrict E, (f z.1,z.2) ∈ S' →
      (condDistrib v f P (f z.1)).map j = (κ (f z.1,z.2)).map fun u => h ((f z.1,z.2),u) := by
  set Q := P.prod ν
  set w : Ω × M → X × M := fun z => (f z.1,z.2)
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν))
  have hw : AEMeasurable w Q :=
    (hf.comp_quasiMeasurePreserving hfst).prodMk measurable_snd.aemeasurable
  have hwE := hw.mono_measure (Measure.restrict_le_self (s := E))
  have hv' : AEMeasurable (fun z : Ω × M => v z.1) Q := hv.comp_quasiMeasurePreserving hfst
  have hvE := hv'.mono_measure (Measure.restrict_le_self (s := E))
  let K : Kernel (X × M) V := (condDistrib v f P).comap (Prod.fst : X × M → X) measurable_fst
  have hQw : Q.map w = (P.map f).prod ν := by
    have := congrArg Measure.fst (marks_neutral P ν hf hv)
    rwa [Measure.fst_map_prodMk₀ hw hv', Measure.fst_compProd] at this
  have hrE : Q.restrict E = Q.restrict (w ⁻¹' S) :=
    Measure.restrict_congr_set (by filter_upwards [hE] with z hz using propext hz)
  have hV : (Q.restrict E).map (fun z => (w z,v z.1)) = ((Q.restrict E).map w) ⊗ₘ K := by
    have h1 : (Q.restrict E).map w = (Q.map w).restrict S := by
      rw [hrE, Measure.restrict_map_of_aemeasurable hw hS]
    have h2 : (Q.restrict E).map (fun z => (w z,v z.1)) =
        (Q.map fun z => (w z,v z.1)).restrict (Prod.fst ⁻¹' S) := by
      rw [hrE, Measure.restrict_map_of_aemeasurable (hw.prodMk hv') (measurable_fst hS)]
      rfl
    have : SFinite (Q.map w) := by rw [hQw]; infer_instance
    rw [h1, h2, restrict_compProd _ _ hS, hQw]
    exact congrArg _ (marks_neutral P ν hf hv)
  let θ := ((Q.restrict E).map w).restrict S'
  let κ₂ : Kernel (X × M) W := (Kernel.id ×ₖ κ).map h
  have hκ₂ : ∀ a, κ₂ a = (κ a).map fun u => h (a,u) := by
    intro a
    rw [Kernel.map_apply _ hh, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hh measurable_prodMk_left]
    rfl
  have key : θ ⊗ₘ (K.map j) = θ ⊗ₘ κ₂ := by
    have hj' : Measurable (Prod.map id j : (X × M) × V → (X × M) × W) := measurable_id.prodMap hj
    have hh' : Measurable fun p : (X × M) × U => (p.1,h p) := measurable_fst.prodMk hh
    have e2 : θ ⊗ₘ κ₂ = (θ ⊗ₘ κ).map fun p => (p.1,h p) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply hh' hs, Measure.compProd_apply (hh' hs)]
      refine lintegral_congr fun a => ?_
      rw [hκ₂, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
      rfl
    rw [e2, Measure.compProd_map hj, restrict_compProd _ _ hS', restrict_compProd _ _ hS', ← hV,
      ← hlaw, Measure.restrict_map_of_aemeasurable (hwE.prodMk hvE) (measurable_fst hS'),
      Measure.restrict_map_of_aemeasurable (hwE.prodMk hY) (measurable_fst hS')]
    have m1 := (hwE.prodMk hvE).mono_measure
      (Measure.restrict_le_self (s := (fun z => (w z,v z.1)) ⁻¹' (Prod.fst ⁻¹' S')))
    have m2 := (hwE.prodMk hY).mono_measure
      (Measure.restrict_le_self (s := (fun z => (w z,Y z)) ⁻¹' (Prod.fst ⁻¹' S')))
    rw [AEMeasurable.map_map_of_aemeasurable hj'.aemeasurable m1,
      AEMeasurable.map_map_of_aemeasurable hh'.aemeasurable m2]
    refine Measure.map_congr ?_
    have hn : NullMeasurableSet (w ⁻¹' S') (Q.restrict E) := hwE.nullMeasurable hS'
    refine (ae_restrict_iff'₀ hn).2 ?_
    filter_upwards [hread] with z hz hz'
    exact Prod.ext rfl (hz hz').symm
  have hae := Kernel.ae_eq_of_compProd_eq key
  have h1 := ae_of_ae_map hwE ((ae_restrict_iff' hS').1 hae)
  filter_upwards [h1] with z hz hz'
  have := hz hz'
  rwa [hκ₂, Kernel.map_apply _ hj, Kernel.comap_apply] at this

end Marks

/-- Readings of different coordinates of a product law are independent. -/
theorem pi_map_select {ι B : Type*} [Fintype ι] [Fintype B] {U : Type*} {W : ι → Type*}
    [MeasurableSpace U] [∀ i, MeasurableSpace (W i)] (μ : B → Measure U)
    [∀ b, IsProbabilityMeasure (μ b)] {β : ι → B} (hβ : Function.Injective β)
    {h : ∀ i, U → W i} (hh : ∀ i, Measurable (h i)) :
    (Measure.pi μ).map (fun u i => h i (u (β i))) = Measure.pi fun i => (μ (β i)).map (h i) := by
  classical
  have : ∀ i, IsProbabilityMeasure ((μ (β i)).map (h i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hh i).aemeasurable).2 inferInstance
  symm
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.map_apply (by fun_prop) (.univ_pi hA)]
  have : (fun (u : B → U) i => h i (u (β i))) ⁻¹' univ.pi A =
      univ.pi fun b => {y | ∀ i, β i = b → h i y ∈ A i} := by
    ext u
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_ofPred_eq]
    exact ⟨fun H b i hi => hi ▸ H i, fun H i => H _ i rfl⟩
  rw [this, Measure.pi_pi]
  have h1 : ∀ i, {y | ∀ i', β i' = β i → h i' y ∈ A i'} = h i ⁻¹' A i := fun i => by
    ext y
    exact ⟨fun H => H i rfl, fun H i' hi => hβ hi ▸ H⟩
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image β)), Finset.prod_image hβ.injOn]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [h1, Measure.map_apply (hh i) (hA i)]
  · intro b _ hb
    have : {y | ∀ i, β i = b → h i y ∈ A i} = univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro i hi
      exact (hb (Finset.mem_image.2 ⟨i,Finset.mem_univ i,hi⟩)).elim
    rw [this, measure_univ]

#print axioms kernel_of_payload
#print axioms pi_map_select

end CriticalFK.P596
