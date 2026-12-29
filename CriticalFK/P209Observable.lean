import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! P209: an event which has the same value at two conditionally independent
extensions of an observation is, up to a null set, an event of the observation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
namespace CriticalFK.P209

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem graph_measurable {r : Y → X} (hr : Measurable r) : Measurable (fun y => (r y, y)) :=
  hr.prodMk measurable_id

/-- The observation of the extension is the observation itself. -/
theorem fibre_null {μ : Measure Y} [IsProbabilityMeasure μ] {r : Y → X} (hr : Measurable r)
    {K : Kernel X Y} [IsMarkovKernel K]
    (hK : μ.map (fun y => (r y, y)) = (μ.map r).compProd K) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ.map r, ∀ᵐ y ∂K x, (x ∈ A ↔ r y ∈ A) := by
  apply Measure.ae_ae_of_ae_compProd (p := fun z : X × Y => (z.1 ∈ A ↔ r z.2 ∈ A))
  rw [← hK, ae_map_iff (graph_measurable hr).aemeasurable]
  · exact ae_of_all _ fun y => Iff.rfl
  · have h1 : MeasurableSet {z : X × Y | z.1 ∈ A} := measurable_fst hA
    have h2 : MeasurableSet {z : X × Y | r z.2 ∈ A} := (hr.comp measurable_snd) hA
    exact h1.iff h2

theorem exists_observable {μ : Measure Y} [IsProbabilityMeasure μ] {r : Y → X}
    (hr : Measurable r) {K : Kernel X Y} [IsMarkovKernel K]
    (hK : μ.map (fun y => (r y, y)) = (μ.map r).compProd K)
    {E : Set Y} (hE : NullMeasurableSet E μ)
    (hinv : ∀ᵐ p ∂(μ.map r).compProd (K.prod K), (p.2.1 ∈ E ↔ p.2.2 ∈ E)) :
    ∃ E' : Set X, MeasurableSet E' ∧ E =ᵐ[μ] r ⁻¹' E' := by
  have : IsProbabilityMeasure (μ.map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  let E₀ := toMeasurable μ E
  have hE₀ : MeasurableSet E₀ := measurableSet_toMeasurable _ _
  have hEE : E₀ =ᵐ[μ] E := hE.toMeasurable_ae_eq
  have hmem : ∀ᵐ y ∂μ, (y ∈ E₀ ↔ y ∈ E) := hEE.mem_iff
  have hsnd : ∀ᵐ z ∂(μ.map r).compProd K, (z.2 ∈ E₀ ↔ z.2 ∈ E) := by
    rw [← hK]
    have hq : Measure.QuasiMeasurePreserving Prod.snd (μ.map (fun y => (r y, y))) μ := by
      refine ⟨measurable_snd, ?_⟩
      rw [Measure.map_map measurable_snd (graph_measurable hr)]
      have e : μ.map (Prod.snd ∘ fun y => (r y, y)) = μ := Measure.map_id
      rw [e]
    exact hq.ae hmem
  have hfib : ∀ᵐ x ∂μ.map r, ∀ᵐ y ∂K x, (y ∈ E₀ ↔ y ∈ E) := Measure.ae_ae_of_ae_compProd hsnd
  have hpair : ∀ᵐ x ∂μ.map r, ∀ᵐ q ∂(K.prod K) x, (q.1 ∈ E ↔ q.2 ∈ E) :=
    Measure.ae_ae_of_ae_compProd hinv
  have h01 : ∀ᵐ x ∂μ.map r, K x E₀ = 0 ∨ K x E₀ = 1 := by
    filter_upwards [hfib, hpair] with x h1 h2
    rw [Kernel.prod_apply] at h2
    have h3 : ∀ᵐ q ∂(K x).prod (K x), (q.1 ∈ E₀ ↔ q.2 ∈ E₀) := by
      filter_upwards [h2, Measure.quasiMeasurePreserving_fst.ae h1,
        Measure.quasiMeasurePreserving_snd.ae h1] with q a b c
      rw [b, c, a]
    have h4 : (K x).prod (K x) (E₀ ×ˢ E₀ᶜ) = 0 :=
      measure_mono_null (fun q hq => fun h => hq.2 (h.1 hq.1)) h3
    rw [Measure.prod_prod, mul_eq_zero] at h4
    rcases h4 with h | h
    · exact Or.inl h
    · exact Or.inr ((prob_compl_eq_zero_iff hE₀).1 h)
  let E' : Set X := {x | K x E₀ = 1}
  have hE' : MeasurableSet E' := (K.measurable_coe hE₀) (measurableSet_singleton 1)
  refine ⟨E', hE', hEE.symm.trans ?_⟩
  have hgraph : ∀ S : Set (X × Y), MeasurableSet S →
      μ ((fun y => (r y, y)) ⁻¹' S) = ∫⁻ x, K x (Prod.mk x ⁻¹' S) ∂μ.map r := fun S hS => by
    rw [← Measure.map_apply (graph_measurable hr) hS, hK, Measure.compProd_apply hS]
  have a1 : μ (E₀ \ r ⁻¹' E') = 0 := by
    have := hgraph (E'ᶜ ×ˢ E₀) (hE'.compl.prod hE₀)
    have e : (fun y => (r y, y)) ⁻¹' (E'ᶜ ×ˢ E₀) = E₀ \ r ⁻¹' E' := by
      ext y; simp [and_comm]
    rw [e] at this
    rw [this, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hE'.compl.prod hE₀))]
    filter_upwards [h01] with x hx
    by_cases h : x ∈ E'
    · have : Prod.mk x ⁻¹' (E'ᶜ ×ˢ E₀) = ∅ := by ext y; simp [h]
      simp [this]
    · have e2 : Prod.mk x ⁻¹' (E'ᶜ ×ˢ E₀) = E₀ := by ext y; simp [h]
      rw [e2]; exact hx.resolve_right h
  have a2 : μ (r ⁻¹' E' \ E₀) = 0 := by
    have := hgraph (E' ×ˢ E₀ᶜ) (hE'.prod hE₀.compl)
    have e : (fun y => (r y, y)) ⁻¹' (E' ×ˢ E₀ᶜ) = r ⁻¹' E' \ E₀ := by
      ext y; simp
    rw [e] at this
    rw [this, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hE'.prod hE₀.compl))]
    filter_upwards with x
    by_cases h : x ∈ E'
    · have e2 : Prod.mk x ⁻¹' (E' ×ˢ E₀ᶜ) = E₀ᶜ := by ext y; simp [h]
      rw [e2]; exact (prob_compl_eq_zero_iff hE₀).2 h
    · have : Prod.mk x ⁻¹' (E' ×ˢ E₀ᶜ) = ∅ := by ext y; simp [h]
      simp [this]
  exact ae_eq_set.2 ⟨a1, a2⟩

/-- Countably many extensions, independent given the observation, on one space. -/
theorem exists_extensions [StandardBorelSpace Y] [Nonempty Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {r : Y → X} (hr : Measurable r) {K : Kernel X Y} [IsMarkovKernel K]
    (hK : μ.map (fun y => (r y, y)) = (μ.map r).compProd K) :
    ∃ (P : Measure (X × (ℕ → I))) (J : ℕ → X × (ℕ → I) → Y), IsProbabilityMeasure P ∧
      (∀ n, Measurable (J n) ∧ P.map (J n) = μ) ∧
      (∀ m n, m ≠ n → P.map (fun ω => (ω.1, (J m ω, J n ω))) = (μ.map r).compProd (K.prod K)) ∧
      ∀ m n, m ≠ n → P.map (fun ω => (r (J m ω), (J m ω, J n ω))) =
        (μ.map r).compProd (K.prod K) := by
  have : IsProbabilityMeasure (μ.map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  obtain ⟨f, hf, hfK⟩ := K.exists_measurable_map_eq_unitInterval
  let π : Measure (ℕ → I) := Measure.infinitePi fun _ => (volume : Measure I)
  let J : ℕ → X × (ℕ → I) → Y := fun n ω => f ω.1 (ω.2 n)
  have hJ : ∀ n, Measurable (J n) := fun n =>
    hf.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
  have hfa : ∀ a, Measurable (f a) := fun a => hf.comp measurable_prodMk_left
  have hpair : ∀ m n, m ≠ n → ((μ.map r).prod π).map (fun ω => (ω.1, (J m ω, J n ω))) =
      (μ.map r).compProd (K.prod K) := by
    intro m n hmn
    have hπ : π.map (fun u => (u m, u n)) = (volume : Measure I).prod volume := by
      have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
        (X := fun _ => id) (fun _ => measurable_id)).indepFun hmn
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable
        (measurable_pi_apply n).aemeasurable).1 hi
      refine h2.trans ?_
      show (π.map fun u => u m).prod (π.map fun u => u n) = _
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    refine Measure.ext fun S hS => ?_
    have hm : Measurable (fun ω : X × (ℕ → I) => (ω.1, (J m ω, J n ω))) :=
      measurable_fst.prodMk ((hJ m).prodMk (hJ n))
    rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.compProd_apply hS]
    refine lintegral_congr fun a => ?_
    rw [Kernel.prod_apply, ← hfK a, Measure.map_prod_map _ _ (hfa a) (hfa a), ← hπ,
      Measure.map_map ((hfa a).prodMap (hfa a))
        ((measurable_pi_apply m).prodMk (measurable_pi_apply n)),
      Measure.map_apply (((hfa a).prodMap (hfa a)).comp
        ((measurable_pi_apply m).prodMk (measurable_pi_apply n)))
        (measurable_prodMk_left hS)]
    rfl
  have hone : ∀ n, ((μ.map r).prod π).map (fun ω => (ω.1, J n ω)) = (μ.map r).compProd K := by
    intro n
    have h := congrArg (Measure.map (fun z : X × (Y × Y) => (z.1, z.2.1))) (hpair n (n+1) (by simp))
    rw [Measure.map_map (by fun_prop) (measurable_fst.prodMk ((hJ n).prodMk (hJ _)))] at h
    refine h.trans (Measure.ext fun S hS => ?_)
    have hm : Measurable (fun z : X × (Y × Y) => (z.1, z.2.1)) := by fun_prop
    rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS]
    refine lintegral_congr fun a => ?_
    rw [Kernel.prod_apply]
    have e : Prod.mk a ⁻¹' ((fun z : X × (Y × Y) => (z.1, z.2.1)) ⁻¹' S) =
      (Prod.mk a ⁻¹' S) ×ˢ (univ : Set Y) := by ext q; simp
    rw [e, Measure.prod_prod, measure_univ, mul_one]
  refine ⟨(μ.map r).prod π, J, inferInstance, fun n => ⟨hJ n, ?_⟩, hpair, fun m n hmn => ?_⟩
  · have h := congrArg (Measure.map Prod.snd) ((hone n).trans hK.symm)
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk (hJ n)),
      Measure.map_map measurable_snd (graph_measurable hr)] at h
    exact h.trans Measure.map_id
  · rw [← hpair m n hmn]
    have hm1 : Measurable (fun ω : X × (ℕ → I) => (r (J m ω), (J m ω, J n ω))) :=
      (hr.comp (hJ m)).prodMk ((hJ m).prodMk (hJ n))
    have hm2 : Measurable (fun ω : X × (ℕ → I) => (ω.1, (J m ω, J n ω))) :=
      measurable_fst.prodMk ((hJ m).prodMk (hJ n))
    have : IsProbabilityMeasure (((μ.map r).prod π).map
      (fun ω => (r (J m ω), (J m ω, J n ω)))) := (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hm1 (hA.prod hB), Measure.map_apply hm2 (hA.prod hB)]
    have hf0 : ∀ᵐ z ∂(μ.map r).compProd K, (z.1 ∈ A ↔ r z.2 ∈ A) := by
      rw [← hK, ae_map_iff (graph_measurable hr).aemeasurable
        (show MeasurableSet {z : X × Y | z.1 ∈ A ↔ r z.2 ∈ A} from
          MeasurableSet.iff (measurable_fst hA) ((hr.comp measurable_snd) hA))]
      exact ae_of_all _ fun y => Iff.rfl
    rw [← hone m] at hf0
    have hf1 := ae_of_ae_map (measurable_fst.prodMk (hJ m)).aemeasurable hf0
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hf1] with ω hω
    simp only [mem_preimage, mem_prod]
    rw [hω]

end CriticalFK.P209
