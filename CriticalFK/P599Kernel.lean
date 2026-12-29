import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import CriticalFK.P323

/-! General facts on kernels for `T7_24_family_actual`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CriticalFK.P599

/-- Iterated sampling with a readout of the pair. -/
theorem bind_map_pair {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] {f : A × B → C}
    (hf : Measurable f) : μ.bind (fun a => (K a).map fun b => f (a,b)) = (μ ⊗ₘ K).map f := by
  have hm : Measurable fun a => (K a).map fun b => f (a,b) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have : (fun a => ((K a).map fun b => f (a,b)) s) = fun a => K a (Prod.mk a ⁻¹' (f ⁻¹' s)) := by
      funext a
      exact Measure.map_apply (f := fun b => f (a,b)) (hf.comp measurable_prodMk_left) hs
    rw [this]
    exact Kernel.measurable_kernel_prodMk_left (hf hs)
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply hf hs, Measure.compProd_apply (hf hs)]
  exact lintegral_congr fun a => Measure.map_apply (f := fun b => f (a,b))
    (hf.comp measurable_prodMk_left) hs

/-- A null set of the first coordinate stays null, for every s-finite kernel. -/
theorem ae_fst_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A)
    [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] {p : A → Prop} (h : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ s ∂(μ ⊗ₘ K), p s.1 := by
  obtain ⟨t,ht,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine measure_mono_null (t := Prod.fst ⁻¹' t) (fun s hs => ht hs) ?_
  rw [Measure.compProd_apply (measurable_fst hm)]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_fst hm))).2 ?_
  have h1 : ∀ᵐ a ∂μ, a ∉ t := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with a ha
  have : Prod.mk a ⁻¹' (Prod.fst ⁻¹' t) = (∅ : Set B) := by ext b; simp [ha]
  simp [this]

/-- A kernel which reads φ(ω) only gives, after φ, the composition with the law of φ. -/
theorem map_compProd_pull {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]
    (μ : Measure Ω) [SFinite μ] (K : Kernel Ω B) [IsSFiniteKernel K] (Kf : Kernel X B)
    [IsSFiniteKernel Kf] {φ : Ω → X} (hφ : AEMeasurable φ μ) (h : ∀ᵐ ω ∂μ, K ω = Kf (φ ω)) :
    (μ ⊗ₘ K).map (fun s => (φ s.1,s.2)) = μ.map φ ⊗ₘ Kf := by
  have hm : Measurable fun s : Ω × B => (hφ.mk φ s.1,s.2) :=
    (hφ.measurable_mk.comp measurable_fst).prodMk measurable_snd
  have h1 : (fun s : Ω × B => (φ s.1,s.2)) =ᵐ[μ ⊗ₘ K] fun s => (hφ.mk φ s.1,s.2) := by
    have h2 : ∀ᵐ s ∂(μ ⊗ₘ K), φ s.1 = hφ.mk φ s.1 :=
      ae_fst_compProd μ K hφ.ae_eq_mk
    exact h2.mono fun s hs => by simp only [hs]
  have : SFinite (μ.map φ) := by rw [Measure.map_congr hφ.ae_eq_mk]; infer_instance
  rw [Measure.map_congr h1, Measure.map_congr hφ.ae_eq_mk]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [h,hφ.ae_eq_mk] with ω h1 h2
  rw [h1,h2]; rfl

/-- An extra variable J, drawn from a kernel of X, does not change the conditional law of Z given X. -/
theorem extra_variable {X B Z : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Z]
    (ν : Measure X) [SFinite ν] (k : Kernel X Z) [IsSFiniteKernel k] (J : Kernel X B)
    [IsSFiniteKernel J] :
    ((ν ⊗ₘ k) ⊗ₘ J.comap Prod.fst measurable_fst).map (fun t => ((t.1.1,t.2),t.1.2)) =
      (ν ⊗ₘ J) ⊗ₘ k.comap Prod.fst measurable_fst := by
  have hm : Measurable fun t : (X × Z) × B => ((t.1.1,t.2),t.1.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : Measurable fun t : (X × Z) × B => f ((t.1.1,t.2),t.1.2) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd h1, Measure.lintegral_compProd hf,
    Measure.lintegral_compProd, Measure.lintegral_compProd]
  · refine lintegral_congr fun x => ?_
    simp only [Kernel.comap_apply]
    exact lintegral_lintegral_swap (f := fun z b => f ((x,b),z)) (by fun_prop)
  · exact Measurable.lintegral_kernel_prod_right' (κ := k.comap Prod.fst measurable_fst) hf
  · exact Measurable.lintegral_kernel_prod_right' (κ := J.comap Prod.fst measurable_fst) h1

theorem condDistrib_of_same_law {Ω Ω' X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ']
    (φ : Ω → X) (φ' : Ω' → X) (ζ : Ω → Z) (ζ' : Ω' → Z)
    (h : μ.map (fun ω => (φ ω,ζ ω)) = μ'.map (fun ω => (φ' ω,ζ' ω))) :
    condDistrib ζ φ μ = condDistrib ζ' φ' μ' := by
  simp only [condDistrib]
  congr 1

/-- The support argument of T7.24 with one library: if Y lies in a finite list which reads the local data
and a library drawn from the local data, its conditional law given the local data has finite support. -/
theorem finite_support_of_library {V L Y Lib : Type} [MeasurableSpace V] [MeasurableSpace L]
    [MeasurableSpace Y] [MeasurableSpace Lib] [StandardBorelSpace Y] [Nonempty Y]
    (ρ : Measure V) [IsProbabilityMeasure ρ] {l : V → L} {y : V → Y} (hl : Measurable l)
    (hy : Measurable y) (lib : Kernel L Lib) [IsMarkovKernel lib] (N : L × Lib → ℕ)
    (w : L × Lib → ℕ → Y) (hN : Measurable N) (hw : ∀ i, Measurable fun q => w q i)
    (h : ∀ᵐ v ∂ρ, ∀ᵐ q ∂lib (l v), ∃ i < N (l v,q), y v = w (l v,q) i) :
    ∀ᵐ a ∂ρ.map l, S14.FiniteSupport (condDistrib y l ρ a) := by
  have hG : MeasurableSet {t : (L × Y) × Lib | ∃ i < N (t.1.1,t.2), t.1.2 = w (t.1.1,t.2) i} := by
    have h1 : Measurable fun t : (L × Y) × Lib => (t.1.1,t.2) := by fun_prop
    have : {t : (L × Y) × Lib | ∃ i < N (t.1.1,t.2), t.1.2 = w (t.1.1,t.2) i} =
        ⋃ i, {t | i < N (t.1.1,t.2)} ∩ {t | t.1.2 = w (t.1.1,t.2) i} := by ext; simp
    rw [this]
    exact .iUnion fun i => (measurableSet_lt measurable_const (hN.comp h1)).inter
      (measurableSet_eq_fun measurable_fst.snd ((hw i).comp h1))
  have hH : MeasurableSet {p : L × Y | ∀ᵐ q ∂lib p.1, ∃ i < N (p.1,q), p.2 = w (p.1,q) i} := by
    have := Kernel.measurable_kernel_prodMk_left (κ := lib.comap (Prod.fst : L × Y → L) measurable_fst)
      hG.compl
    exact this (measurableSet_singleton 0)
  have h1 : ∀ᵐ p ∂ρ.map (fun v => (l v,y v)), ∀ᵐ q ∂lib p.1, ∃ i < N (p.1,q), p.2 = w (p.1,q) i :=
    (ae_map_iff (hl.prodMk hy).aemeasurable hH).2 h
  rw [← compProd_map_condDistrib hl.aemeasurable hy.aemeasurable] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with a ha
  have hs : MeasurableSet {p : Y × Lib | ∃ i < N (a,p.2), p.1 = w (a,p.2) i} :=
    (by fun_prop : Measurable fun p : Y × Lib => ((a,p.1),p.2)) hG
  obtain ⟨q,hq⟩ := ((Measure.ae_ae_comm hs).1 ha).exists
  refine ⟨(w (a,q)) '' Iio (N (a,q)),(finite_Iio _).image _,?_⟩
  refine (prob_compl_eq_zero_iff ((finite_Iio _).image _).measurableSet).1 ?_
  refine mem_ae_iff.1 (hq.mono fun z hz => ?_)
  obtain ⟨i,hi,he⟩ := hz
  exact ⟨i,hi,he.symm⟩

end CriticalFK.P599
