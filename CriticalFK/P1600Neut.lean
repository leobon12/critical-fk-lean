import CriticalFK.P1382Couple

/-! P1600: neutrality tested on rectangles, and the statement "a member is coupled with its limit along r" on any
sample space. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1600
open P1382

variable {X Y T E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] [MeasurableSpace E]

/-- Given T' the variable E' has the law q(T'), whatever β is. -/
def Neut (μ : Measure X) (T' : X → T) (β : X → Y) (E' : X → E) (q : Kernel T E) : Prop :=
  ∀ D : Set (T × Y), MeasurableSet D → ∀ F : Set E, MeasurableSet F →
    μ {x | (T' x, β x) ∈ D ∧ E' x ∈ F} = ∫⁻ x in {x | (T' x, β x) ∈ D}, q (T' x) F ∂μ

theorem neut_iff {μ : Measure X} [IsProbabilityMeasure μ] {T' : X → T} {β : X → Y} {E' : X → E} {q : Kernel T E}
    [IsMarkovKernel q] (hT : Measurable T') (hβ : Measurable β) (hE : Measurable E') :
    Neut μ T' β E' q ↔ μ.map (fun x => ((T' x, β x), E' x)) =
      μ.map (fun x => (T' x, β x)) ⊗ₘ q.comap Prod.fst measurable_fst := by
  have h1 : Measurable fun x => (T' x, β x) := hT.prodMk hβ
  have : IsProbabilityMeasure (μ.map fun x => (T' x, β x)) :=
    (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map fun x => ((T' x, β x), E' x)) :=
    (Measure.isProbabilityMeasure_map_iff (h1.prodMk hE).aemeasurable).2 inferInstance
  have hr : ∀ D : Set (T × Y), MeasurableSet D → ∀ F : Set E, MeasurableSet F →
      (μ.map (fun x => (T' x, β x)) ⊗ₘ q.comap Prod.fst measurable_fst) (D ×ˢ F) =
        ∫⁻ x in {x | (T' x, β x) ∈ D}, q (T' x) F ∂μ := fun D hD F hF => by
    rw [Measure.compProd_apply_prod hD hF, setLIntegral_map hD (Kernel.measurable_coe _ hF) h1]
    rfl
  constructor
  · intro h
    refine Measure.ext_prod fun {D F} hD hF => ?_
    rw [hr D hD F hF, Measure.map_apply (h1.prodMk hE) (hD.prod hF)]
    exact h D hD F hF
  · intro h D hD F hF
    rw [← hr D hD F hF, ← h, Measure.map_apply (h1.prodMk hE) (hD.prod hF)]
    rfl

theorem Neut.comp {Y' : Type} [MeasurableSpace Y'] {μ : Measure X} {T' : X → T} {β : X → Y} {E' : X → E}
    {q : Kernel T E} (h : Neut μ T' β E' q) {f : T × Y → Y'} (hf : Measurable f) :
    Neut μ T' (fun x => f (T' x, β x)) E' q := fun D hD F hF =>
  h ((fun p : T × Y => (p.1, f p)) ⁻¹' D) ((measurable_fst.prodMk hf) hD) F hF

/-- Independent noise may be added. -/
theorem Neut.noise {U Y' : Type} [MeasurableSpace U] [MeasurableSpace Y'] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure U} [IsProbabilityMeasure ν] {T' : X → T} {β : X → Y} {E' : X → E} {q : Kernel T E} [IsMarkovKernel q]
    (hT : Measurable T') (hβ : Measurable β) (hE : Measurable E') (h : Neut μ T' β E' q)
    {f : (T × Y) × U → Y'} (hf : Measurable f) :
    Neut (μ.prod ν) (fun z => T' z.1) (fun z => f ((T' z.1, β z.1), z.2)) (fun z => E' z.1) q := by
  intro D hD F hF
  have hg : Measurable fun p : (T × Y) × U => (p.1.1, f p) := measurable_fst.fst.prodMk hf
  have h1 : Measurable fun z : X × U => (((T' z.1, β z.1), z.2) : (T × Y) × U) :=
    ((hT.comp measurable_fst).prodMk (hβ.comp measurable_fst)).prodMk measurable_snd
  have hA : MeasurableSet {z : X × U | (T' z.1, f ((T' z.1, β z.1), z.2)) ∈ D} := h1 (hg hD)
  have hB : MeasurableSet {z : X × U | (T' z.1, f ((T' z.1, β z.1), z.2)) ∈ D ∧ E' z.1 ∈ F} :=
    hA.inter ((hE.comp measurable_fst) hF)
  have hq : Measurable fun x => q (T' x) F := (q.measurable_coe hF).comp hT
  rw [Measure.prod_apply_symm hB, ← lintegral_indicator hA]
  refine Eq.trans ?_ (lintegral_prod_symm' _ ((hq.comp measurable_fst).indicator hA)).symm
  refine lintegral_congr fun u => ?_
  have hDu : MeasurableSet ((fun p : T × Y => (p.1, f (p, u))) ⁻¹' D) :=
    (hg.comp (measurable_id.prodMk measurable_const)) hD
  refine (h _ hDu F hF).trans ?_
  have hDu' : MeasurableSet {x | (T' x, β x) ∈ (fun p : T × Y => (p.1, f (p, u))) ⁻¹' D} := (hT.prodMk hβ) hDu
  rw [← lintegral_indicator hDu']
  rfl

theorem Neut.pull {X' : Type} [MeasurableSpace X'] {μ : Measure X} {μ' : Measure X'} {Ψ : X' → X} (hΨ : Measurable Ψ)
    (hμ : μ'.map Ψ = μ) {T' : X → T} {β : X → Y} {E' : X → E} {q : Kernel T E}
    (hT : Measurable T') (hβ : Measurable β) (hE : Measurable E') (h : Neut μ T' β E' q) :
    Neut μ' (T' ∘ Ψ) (β ∘ Ψ) (E' ∘ Ψ) q := by
  intro D hD F hF
  have hA : MeasurableSet {x | (T' x, β x) ∈ D} := (hT.prodMk hβ) hD
  have hB : MeasurableSet {x | (T' x, β x) ∈ D ∧ E' x ∈ F} := hA.inter (hE hF)
  have h1 := h D hD F hF
  have hq : Measurable fun x => q (T' x) F := (q.measurable_coe hF).comp hT
  rw [← hμ, Measure.map_apply hΨ hB, setLIntegral_map hA hq hΨ] at h1
  exact h1

end CriticalFK.P1600
