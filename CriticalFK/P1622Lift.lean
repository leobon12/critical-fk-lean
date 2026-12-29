import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import CriticalFK.P701Measure

/-! P1622: couplings over a given coupling P of the fields. X and Y are sample spaces with laws μ, ν; φ, ψ read the fields. A family of finite measures on X × Y
`Covers` P if together they meet almost every pair (sample of x, fields of y) over P. Covering is kept if one restricts to sets which exhaust X, projects,
and passes to finer samples; at the end the family is glued to one coupling whose fields have exactly the law P. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace CriticalFK.P1622

section Cover
variable {F X Y X' Y' : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']

/-- The measures Γ i on X × Y reach, over P, almost every sample x (whose fields can occur in P) together with almost every partner F' of its fields. -/
def Covers (P : Measure (F × F)) [IsFiniteMeasure P] (μ : Measure X) (φ : X → F) (ψ : Y → F) {ι : Type} (Γ : ι → Measure (X × Y)) : Prop :=
  ∀ N : Set (X × F), MeasurableSet N → (∀ i, ∀ᵐ r ∂Γ i, (r.1,ψ r.2) ∉ N) →
    ∀ᵐ x ∂μ, P.fst.rnDeriv (μ.map φ) (φ x) ≠ 0 → P.condKernel (φ x) {f | (x,f) ∈ N} = 0

variable {P : Measure (F × F)} [IsFiniteMeasure P] {μ : Measure X} {φ : X → F} {ψ : Y → F} {ι κ : Type}

theorem Covers.mono {Γ Γ' : ι → Measure (X × Y)} (h : Covers P μ φ ψ Γ) (hi : ∀ i, Γ i ≪ Γ' i) : Covers P μ φ ψ Γ' :=
  fun N hN h' => h N hN fun i => (hi i).ae_le (h' i)

theorem Covers.reindex {Γ : ι → Measure (X × Y)} {Γ' : κ → Measure (X × Y)} (h : Covers P μ φ ψ Γ) (hi : ∀ i, ∃ k, Γ i ≪ Γ' k) :
    Covers P μ φ ψ Γ' :=
  fun N hN h' => h N hN fun i => by obtain ⟨k,hk⟩ := hi i; exact hk.ae_le (h' k)

/-- Restriction to sets which exhaust X. -/
theorem covers_restrict [Countable κ] {Γ : κ → ι → Measure (X × Y)} (h : ∀ k, Covers P μ φ ψ (Γ k)) {B : κ → Set X}
    (hB : ∀ k, MeasurableSet (B k)) (hc : ∀ᵐ x ∂μ, ∃ k, x ∈ B k) :
    Covers P μ φ ψ fun p : κ × ι => (Γ p.1 p.2).restrict (Prod.fst ⁻¹' B p.1) := by
  intro N hN h'
  have h1 : ∀ k, ∀ᵐ x ∂μ, P.fst.rnDeriv (μ.map φ) (φ x) ≠ 0 → P.condKernel (φ x) {f | (x,f) ∈ N ∩ Prod.fst ⁻¹' B k} = 0 := fun k => by
    refine h k _ (hN.inter (measurable_fst (hB k))) fun i => ?_
    have h2 := (ae_restrict_iff' (measurable_fst (hB k))).1 (h' (k,i))
    exact h2.mono fun r hr hm => hr hm.2 hm.1
  filter_upwards [ae_all_iff.2 h1, hc] with x hx ⟨k,hk⟩ hg
  have h3 := hx k hg
  have e : {f | (x,f) ∈ N ∩ Prod.fst ⁻¹' B k} = {f | (x,f) ∈ N} := by ext f; simp [hk]
  rwa [e] at h3

theorem good_measurable [IsFiniteMeasure μ] (hφ : Measurable φ) {N : Set (X × F)} (hN : MeasurableSet N) :
    MeasurableSet {x | P.fst.rnDeriv (μ.map φ) (φ x) ≠ 0 → P.condKernel (φ x) {f | (x,f) ∈ N} = 0} := by
  have h1 : Measurable fun x => P.fst.rnDeriv (μ.map φ) (φ x) := (Measure.measurable_rnDeriv _ _).comp hφ
  have h2 : Measurable fun x => (P.condKernel.comap φ hφ) x (Prod.mk x ⁻¹' N) := Kernel.measurable_kernel_prodMk_left hN
  have h3 : MeasurableSet {x | P.fst.rnDeriv (μ.map φ) (φ x) = 0} := h1 (measurableSet_singleton 0)
  have h4 : MeasurableSet {x | (P.condKernel.comap φ hφ) x (Prod.mk x ⁻¹' N) = 0} := h2 (measurableSet_singleton 0)
  have e : {x | P.fst.rnDeriv (μ.map φ) (φ x) ≠ 0 → P.condKernel (φ x) {f | (x,f) ∈ N} = 0} =
      {x | P.fst.rnDeriv (μ.map φ) (φ x) = 0} ∪ {x | (P.condKernel.comap φ hφ) x (Prod.mk x ⁻¹' N) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, Kernel.comap_apply]
    exact ⟨fun h => or_iff_not_imp_left.2 h, fun h => or_iff_not_imp_left.1 h⟩
  rw [e]; exact h3.union h4

/-- Projection. -/
theorem covers_push [IsFiniteMeasure μ] {T : X → X'} {S : Y → Y'} (hT : Measurable T) (hS : Measurable S) {φ' : X' → F} {ψ' : Y' → F}
    (hφ : Measurable φ') {Γ : ι → Measure (X × Y)} (h : Covers P μ (φ' ∘ T) (ψ' ∘ S) Γ) :
    Covers P (μ.map T) φ' ψ' fun i => (Γ i).map (Prod.map T S) := by
  intro N hN h'
  have h1 := h {z | (T z.1,z.2) ∈ N} ((hT.comp measurable_fst).prodMk measurable_snd hN) fun i =>
    ae_of_ae_map (hT.prodMap hS).aemeasurable (h' i)
  refine (ae_map_iff hT.aemeasurable (good_measurable hφ hN)).2 ?_
  rw [Measure.map_map hφ hT]
  exact h1

/-- Finer samples: T, S read coarse samples, Γ couples these. -/
def lift [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (T : X → X') (S : Y → Y') (Γ : Measure (X' × Y')) : Measure (X × Y) :=
  Γ.bind ((condDistrib id T μ) ∥ₖ (condDistrib id S ν))

section Lift
variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {T : X → X'} {S : Y → Y'} {Γ : Measure (X' × Y')}

instance [IsFiniteMeasure Γ] : IsFiniteMeasure (lift μ ν T S Γ) := by unfold lift; infer_instance

/-- What holds given T for almost every sample. -/
theorem fibre_ae (hT : Measurable T) {A : Set (X' × X)} (hA : MeasurableSet A) (h : ∀ᵐ x ∂μ, (T x,x) ∈ A) :
    ∀ᵐ x' ∂μ.map T, ∀ᵐ x ∂condDistrib id T μ x', (x',x) ∈ A := by
  have h1 : μ.map T ⊗ₘ condDistrib id T μ = μ.map fun x => (T x,x) := compProd_map_condDistrib hT.aemeasurable aemeasurable_id
  refine Measure.ae_ae_of_ae_compProd ?_
  rw [h1]
  exact (ae_map_iff (hT.prodMk measurable_id).aemeasurable hA).2 h

theorem lift_ae [IsFiniteMeasure Γ] {A : Set (X × Y)} (hA : MeasurableSet A)
    (h : ∀ᵐ r ∂Γ, ∀ᵐ x ∂condDistrib id T μ r.1, ∀ᵐ y ∂condDistrib id S ν r.2, (x,y) ∈ A) : ∀ᵐ q ∂lift μ ν T S Γ, q ∈ A := by
  refine (Measure.ae_comp_iff hA).2 ?_
  filter_upwards [h] with r hr
  rw [Kernel.parallelComp_apply]
  exact (Measure.ae_prod_iff_ae_ae hA).2 hr

theorem lift_fst [IsFiniteMeasure Γ] (hT : Measurable T) (h : Γ.map Prod.fst ≪ μ.map T) : (lift μ ν T S Γ).map Prod.fst ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply measurable_fst hA]
  have h1 : ∀ᵐ x ∂μ, (T x,x) ∈ (Prod.snd ⁻¹' Aᶜ : Set (X' × X)) := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 := ae_of_ae_map measurable_fst.aemeasurable (h.ae_le (fibre_ae hT (measurable_snd hA.compl) h1))
  refine measure_eq_zero_iff_ae_notMem.2 (lift_ae (A := (Prod.fst ⁻¹' A)ᶜ) (measurable_fst hA).compl ?_)
  filter_upwards [h2] with r hr
  exact hr.mono fun x hx => ae_of_all _ fun y => hx

theorem lift_snd [IsFiniteMeasure Γ] (hS : Measurable S) (h : Γ.map Prod.snd ≪ ν.map S) : (lift μ ν T S Γ).map Prod.snd ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply measurable_snd hA]
  have h1 : ∀ᵐ x ∂ν, (S x,x) ∈ (Prod.snd ⁻¹' Aᶜ : Set (Y' × Y)) := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 := ae_of_ae_map measurable_snd.aemeasurable (h.ae_le (fibre_ae hS (measurable_snd hA.compl) h1))
  refine measure_eq_zero_iff_ae_notMem.2 (lift_ae (A := (Prod.snd ⁻¹' A)ᶜ) (measurable_snd hA).compl ?_)
  filter_upwards [h2] with r hr
  exact ae_of_all _ fun x => hr

/-- The lift reads the coarse coupling. -/
theorem lift_map [MeasurableEq X'] [MeasurableEq Y'] [IsFiniteMeasure Γ] (hT : Measurable T) (hS : Measurable S) (h1 : Γ.map Prod.fst ≪ μ.map T) (h2 : Γ.map Prod.snd ≪ ν.map S) :
    (lift μ ν T S Γ).map (Prod.map T S) = Γ := by
  have g1 := ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le (fibre_ae (μ := μ) hT (A := {z | T z.2 = z.1})
    (measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst) (ae_of_all _ fun x => rfl)))
  have g2 := ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le (fibre_ae (μ := ν) hS (A := {z | S z.2 = z.1})
    (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst) (ae_of_all _ fun x => rfl)))
  ext A hA
  have hm := hT.prodMap hS
  rw [Measure.map_apply hm hA, lift, Measure.bind_apply (hm hA) (Kernel.aemeasurable _)]
  rw [← lintegral_indicator_one hA]
  refine lintegral_congr_ae ?_
  filter_upwards [g1,g2] with r e1 e2
  rw [Kernel.parallelComp_apply]
  have h3 : ∀ᵐ q ∂(condDistrib id T μ r.1).prod (condDistrib id S ν r.2), Prod.map T S q = r := by
    have a1 : ∀ᵐ q ∂(condDistrib id T μ r.1).prod (condDistrib id S ν r.2), T q.1 = r.1 := Measure.quasiMeasurePreserving_fst.ae e1
    have a2 : ∀ᵐ q ∂(condDistrib id T μ r.1).prod (condDistrib id S ν r.2), S q.2 = r.2 := Measure.quasiMeasurePreserving_snd.ae e2
    filter_upwards [a1,a2] with q b1 b2
    exact Prod.ext b1 b2
  by_cases hr : r ∈ A
  · rw [indicator_of_mem hr, Pi.one_apply]
    have h4 : ∀ᵐ q ∂(condDistrib id T μ r.1).prod (condDistrib id S ν r.2), q ∈ Prod.map T S ⁻¹' A :=
      h3.mono fun q hq => by change Prod.map T S q ∈ A; rwa [hq]
    exact (measure_congr (eventuallyEqSet_univ.2 h4)).trans measure_univ
  · rw [indicator_of_notMem hr]
    exact measure_eq_zero_iff_ae_notMem.2 (h3.mono fun q hq => by change Prod.map T S q ∉ A; rwa [hq])


theorem fibre_ae' (hT : Measurable T) {A : Set (X' × X)} (hA : MeasurableSet A)
    (h : ∀ᵐ x' ∂μ.map T, ∀ᵐ x ∂condDistrib id T μ x', (x',x) ∈ A) : ∀ᵐ x ∂μ, (T x,x) ∈ A := by
  have h1 : μ.map T ⊗ₘ condDistrib id T μ = μ.map fun x => (T x,x) := compProd_map_condDistrib hT.aemeasurable aemeasurable_id
  have h2 := (Measure.ae_compProd_iff hA).2 h
  rw [h1] at h2
  exact ae_of_ae_map (hT.prodMk measurable_id).aemeasurable h2

theorem covers_lift [MeasurableEq Y'] (hT : Measurable T) (hS : Measurable S) {φ' : X' → F} {ψ' : Y' → F} (hφ : Measurable φ') (hψ : Measurable ψ')
    {Γ : ι → Measure (X' × Y')} [∀ i, IsFiniteMeasure (Γ i)] (h2 : ∀ i, (Γ i).map Prod.snd ≪ ν.map S)
    (h : Covers P (μ.map T) φ' ψ' Γ) : Covers P μ (φ' ∘ T) (ψ' ∘ S) fun i => lift μ ν T S (Γ i) := by
  intro N hN h'
  have hm : Measurable fun z : (X' × F) × X => ((z.2,z.1.2) : X × F) := measurable_snd.prodMk measurable_fst.snd
  let κ' : Kernel (X' × F) X := (condDistrib id T μ).comap Prod.fst measurable_fst
  have hN' : MeasurableSet {z : X' × F | κ' z {x | (x,z.2) ∈ N} ≠ 0} :=
    ((Kernel.measurable_kernel_prodMk_left (κ := κ') (hm hN)) (measurableSet_singleton 0)).compl
  have hs := h _ hN' fun i => by
    have hA : MeasurableSet {q : X × Y | (q.1,ψ' (S q.2)) ∉ N} :=
      ((measurable_fst.prodMk ((hψ.comp hS).comp measurable_snd)) hN).compl
    have a1 := (Measure.ae_comp_iff hA).1 (h' i)
    have g2 := ae_of_ae_map measurable_snd.aemeasurable ((h2 i).ae_le (fibre_ae (μ := ν) hS (A := {z | S z.2 = z.1})
      (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst) (ae_of_all _ fun x => rfl)))
    filter_upwards [a1,g2] with r e1 e2
    rw [Kernel.parallelComp_apply] at e1
    have e3 := (Measure.ae_prod_iff_ae_ae hA).1 e1
    change ¬(κ' _ _ ≠ 0)
    rw [not_not]
    refine measure_eq_zero_iff_ae_notMem.2 (e3.mono fun x hx => ?_)
    obtain ⟨y,hy1,hy2⟩ := (hx.and e2).exists
    change (x,ψ' r.2) ∉ N
    rw [← hy2]; exact hy1
  have e : (μ.map T).map φ' = μ.map (φ' ∘ T) := Measure.map_map hφ hT
  have hA : MeasurableSet {z : X' × X | P.fst.rnDeriv (μ.map (φ' ∘ T)) (φ' z.1) ≠ 0 → P.condKernel (φ' z.1) {f | (z.2,f) ∈ N} = 0} := by
    have m1 : Measurable fun z : X' × X => P.fst.rnDeriv (μ.map (φ' ∘ T)) (φ' z.1) :=
      (Measure.measurable_rnDeriv _ _).comp (hφ.comp measurable_fst)
    have m2 := Kernel.measurable_kernel_prodMk_left (κ := P.condKernel.comap (fun z : X' × X => φ' z.1) (hφ.comp measurable_fst))
      (t := {w | (w.1.2,w.2) ∈ N}) ((measurable_fst.snd.prodMk measurable_snd) hN)
    have m3 := m1 (measurableSet_singleton 0)
    have m4 := m2 (measurableSet_singleton 0)
    convert m3.union m4 using 1
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_singleton_iff, Kernel.comap_apply]
    exact ⟨fun h => or_iff_not_imp_left.2 h, fun h => or_iff_not_imp_left.1 h⟩
  refine fibre_ae' hT hA ?_
  rw [← e]
  filter_upwards [hs] with x' hx'
  by_cases hg : P.fst.rnDeriv ((μ.map T).map φ') (φ' x') = 0
  · exact ae_of_all _ fun x h => absurd hg h
  have h3 : ∀ᵐ f ∂P.condKernel (φ' x'), ∀ᵐ x ∂condDistrib id T μ x', (x,f) ∉ N := by
    refine (measure_eq_zero_iff_ae_notMem.1 (hx' hg)).mono fun f hf => ?_
    exact measure_eq_zero_iff_ae_notMem.1 (not_not.1 hf)
  have h4 : MeasurableSet {z : F × X | (z.2,z.1) ∉ N} := (measurable_swap hN).compl
  have h5 := (Measure.ae_ae_comm h4).1 h3
  exact h5.mono fun x hx _ => measure_eq_zero_iff_ae_notMem.2 hx

end Lift

/-! The end: one coupling with the fields P. -/

theorem fields_ac [IsFiniteMeasure μ] (hφ : Measurable φ) (hψ : Measurable ψ) (hP : P.fst ≪ μ.map φ) {Γ : ι → Measure (X × Y)}
    (h : Covers P μ φ ψ Γ) : P ≪ Measure.sum fun i => (Γ i).map (Prod.map φ ψ) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.sum_apply_eq_zero' hA] at h0
  have hm := hφ.prodMap hψ
  have h1 := h {z | (φ z.1,z.2) ∈ A} ((hφ.comp measurable_fst).prodMk measurable_snd hA) fun i => by
    have := h0 i
    rw [Measure.map_apply hm hA] at this
    exact measure_eq_zero_iff_ae_notMem.1 this
  have hA' : MeasurableSet {f | P.fst.rnDeriv (μ.map φ) f ≠ 0 → P.condKernel f (Prod.mk f ⁻¹' A) = 0} := by
    have := good_measurable (P := P) (μ := μ.map φ) (φ := id) measurable_id hA
    rw [Measure.map_id] at this
    exact this
  have h2 : ∀ᵐ f ∂μ.map φ, P.fst.rnDeriv (μ.map φ) f ≠ 0 → P.condKernel f (Prod.mk f ⁻¹' A) = 0 :=
    (ae_map_iff hφ.aemeasurable hA').2 h1
  have h3 : ∀ᵐ f ∂P.fst, P.fst.rnDeriv (μ.map φ) f ≠ 0 := (Measure.rnDeriv_pos hP).mono fun f hf => hf.ne'
  rw [← P.disintegrate P.condKernel, Measure.compProd_apply hA]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hP.ae_le h2,h3] with f a b using a b

theorem covers_first [IsFiniteMeasure μ] (hφ : Measurable φ) (hP : μ.map φ ≪ P.fst) (hP' : P.fst ≪ μ.map φ) {Γ : ι → Measure (X × Y)}
    (h : Covers P μ φ ψ Γ) : μ ≪ Measure.sum fun i => (Γ i).map Prod.fst := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.sum_apply_eq_zero' hA] at h0
  have h1 := h (Prod.fst ⁻¹' A) (measurable_fst hA) fun i => by
    have := h0 i
    rw [Measure.map_apply measurable_fst hA] at this
    exact measure_eq_zero_iff_ae_notMem.1 this
  have h2 : ∀ᵐ f ∂μ.map φ, P.fst.rnDeriv (μ.map φ) f ≠ 0 := hP.ae_le ((Measure.rnDeriv_pos hP').mono fun f hf => hf.ne')
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1,ae_of_ae_map hφ.aemeasurable h2] with x a b hx
  have h3 := a b
  have e : {f : F | (x,f) ∈ (Prod.fst ⁻¹' A : Set (X × F))} = univ := eq_univ_of_forall fun f => hx
  rw [e, measure_univ] at h3
  exact one_ne_zero h3

/-- Countably many finite measures on Z whose readings a together have the null sets of P, become one measure with reading P and with the same null sets. -/
theorem exists_exact {Z : Type} [MeasurableSpace Z] [Countable ι] (Λ : ι → Measure Z) [∀ i, IsFiniteMeasure (Λ i)] {a : Z → F × F}
    (ha : ∀ i, AEMeasurable a (Λ i)) (h1 : ∀ i, (Λ i).map a ≪ P) (h2 : P ≪ Measure.sum fun i => (Λ i).map a) :
    ∃ Λ' : Measure Z, Λ'.map a = P ∧ Λ' ≪ Measure.sum Λ ∧ Measure.sum Λ ≪ Λ' := by
  let Λ₀ := (Measure.sum Λ).toFinite
  have b1 : Λ₀ ≪ Measure.sum Λ := toFinite_absolutelyContinuous _
  have b2 : Measure.sum Λ ≪ Λ₀ := absolutelyContinuous_toFinite _
  have hs : AEMeasurable a (Measure.sum Λ) := aemeasurable_sum_measure_iff.2 ha
  have h0 : AEMeasurable a Λ₀ := hs.mono_ac b1
  have e1 : (Measure.sum Λ).map a = Measure.sum fun i => (Λ i).map a := Measure.map_sum hs
  have c1 : Λ₀.map a ≪ P := by
    have := P701.map_ac b1 hs
    rw [e1] at this
    exact this.trans (Measure.absolutelyContinuous_sum_left h1)
  have c2 : P ≪ Λ₀.map a := by
    rw [← e1] at h2
    exact h2.trans (P701.map_ac b2 h0)
  let d := P.rnDeriv (Λ₀.map a)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  refine ⟨Λ₀.withDensity (d ∘ a),?_,(withDensity_absolutelyContinuous _ _).trans b1,b2.trans ?_⟩
  · ext A hA
    have hw : (Λ₀.withDensity (d ∘ a)) ≪ Λ₀ := withDensity_absolutelyContinuous _ _
    have h3 : (Λ₀.withDensity (d ∘ a)).map a A = ∫⁻ z in A, d z ∂Λ₀.map a := by
      rw [Measure.map_apply_of_aemeasurable (h0.mono_ac hw) hA, withDensity_apply₀ _ (h0.mono_ac hw |>.nullMeasurableSet_preimage hA |> fun h => (h0.nullMeasurableSet_preimage hA)),
        ← lintegral_indicator₀ (h0.nullMeasurableSet_preimage hA), ← lintegral_indicator hA, lintegral_map' (hd.indicator hA).aemeasurable h0]
      rfl
    rw [h3, ← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ c2]
  · refine withDensity_absolutelyContinuous' (hd.comp_aemeasurable h0) ?_
    exact ae_of_ae_map h0 (c1.ae_le ((Measure.rnDeriv_pos c2).mono fun f hf => hf.ne'))

end Cover
end CriticalFK.P1622
