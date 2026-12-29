import CriticalFK.P564Varying
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Two general facts on weak limits: finite cylinders are enough on a countable product, and a
law which is built in two layers (header, then the rest given the header) converges if both
layers do. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal
namespace CriticalFK.P564

variable {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Forget all coordinates outside of a finite set. -/
def cut (I : Finset ι) (z : X × (ι → E)) : X × (I → E) := (z.1, fun i => z.2 i)

theorem continuous_cut (I : Finset ι) : Continuous (cut (X := X) (E := E) I) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.1).comp continuous_snd)

/-- The largest open set of finite readings which stays inside of G. -/
def inner (G : Set (X × (ι → E))) (I : Finset ι) : Set (X × (I → E)) :=
  ⋃₀ {V | IsOpen V ∧ cut I ⁻¹' V ⊆ G}

theorem isOpen_inner (G : Set (X × (ι → E))) (I : Finset ι) : IsOpen (inner G I) :=
  isOpen_sUnion fun _ h => h.1

theorem inner_mono (G : Set (X × (ι → E))) : Monotone fun I => cut I ⁻¹' inner G I := by
  rintro I J hIJ z ⟨V, ⟨hV, hG⟩, hz⟩
  let r : X × (J → E) → X × (I → E) := fun w => (w.1, fun i => w.2 ⟨i.1, hIJ i.2⟩)
  have hr : Continuous r :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
  exact ⟨r ⁻¹' V, ⟨hV.preimage hr, fun w hw => hG hw⟩, hz⟩

theorem iUnion_inner {G : Set (X × (ι → E))} (hG : IsOpen G) :
    ⋃ I, cut I ⁻¹' inner G I = G := by
  apply Subset.antisymm
  · rintro z hz
    obtain ⟨I, V, ⟨-, hV⟩, hz⟩ := mem_iUnion.1 hz
    exact hV hz
  · intro z hz
    obtain ⟨A, B, hA, hB, h1, h2, hAB⟩ := isOpen_prod_iff.1 hG z.1 z.2 hz
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hB z.2 h2
    refine mem_iUnion.2 ⟨I, A ×ˢ univ.pi fun i : I => u i, ⟨?_, ?_⟩, ⟨h1, fun i _ => (hu i i.2).2⟩⟩
    · exact hA.prod (isOpen_set_pi finite_univ fun i _ => (hu i i.2).1)
    · rintro w ⟨hw1, hw2⟩
      exact hAB ⟨hw1, hsub fun i hi => hw2 ⟨i, hi⟩ (mem_univ _)⟩

variable [MeasurableSpace X] [MeasurableSpace E]

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem measurable_cut (I : Finset ι) : Measurable (cut (X := X) (E := E) I) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply i.1).comp measurable_snd)

variable [SecondCountableTopology X] [PseudoMetrizableSpace X] [BorelSpace X]
  [SecondCountableTopology E] [PseudoMetrizableSpace E] [BorelSpace E] [Countable ι]

omit [SecondCountableTopology X] in
/-- Finite cylinders determine weak convergence to a given probability law. -/
theorem weak_of_cylinders {μ : ℕ → Measure (X × (ι → E))} {ν : Measure (X × (ι → E))}
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    (h : ∀ (I : Finset ι) (f : (X × (I → E)) →ᵇ ℝ),
      Tendsto (fun j => ∫ z, f (cut I z) ∂μ j) atTop (𝓝 (∫ z, f (cut I z) ∂ν)))
    (f : (X × (ι → E)) →ᵇ ℝ) : Tendsto (fun j => ∫ z, f z ∂μ j) atTop (𝓝 (∫ z, f z ∂ν)) := by
  let P : ℕ → ProbabilityMeasure (X × (ι → E)) := fun j => ⟨μ j, hμ j⟩
  let Q : ProbabilityMeasure (X × (ι → E)) := ⟨ν, hν⟩
  suffices hPQ : Tendsto P atTop (𝓝 Q) from
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPQ f
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG => ?_
  change ν G ≤ liminf (fun j => μ j G) atTop
  have hU := iUnion_inner hG
  have hsup : ν G = ⨆ I, ν (cut I ⁻¹' inner G I) := by
    conv_lhs => rw [← hU]
    exact (inner_mono G).directed_le.measure_iUnion
  rw [hsup]
  refine iSup_le fun I => ?_
  have hc := (measurable_cut (X := X) (E := E) I)
  have isProbabilityMeasure_map' : ∀ {m : Measure (X × (ι → E))} [IsProbabilityMeasure m],
      IsProbabilityMeasure (m.map (cut I)) := fun {m} _ => ⟨by
    rw [Measure.map_apply hc .univ, preimage_univ, measure_univ]⟩
  let P' : ℕ → ProbabilityMeasure (X × (I → E)) := fun j =>
    ⟨(μ j).map (cut I), isProbabilityMeasure_map'⟩
  let Q' : ProbabilityMeasure (X × (I → E)) := ⟨ν.map (cut I), isProbabilityMeasure_map'⟩
  have hP : Tendsto P' atTop (𝓝 Q') := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    have e : ∀ m : Measure (X × (ι → E)), ∫ w, g w ∂m.map (cut I) = ∫ z, g (cut I z) ∂m :=
      fun m => integral_map hc.aemeasurable g.continuous.measurable.aestronglyMeasurable
    change Tendsto (fun j => ∫ w, g w ∂(μ j).map (cut I)) atTop (𝓝 (∫ w, g w ∂ν.map (cut I)))
    simp only [e]
    exact h I g
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (isOpen_inner G I)
  change ν.map (cut I) _ ≤ liminf (fun j => (μ j).map (cut I) _) atTop at hle
  simp only [Measure.map_apply hc (isOpen_inner G I).measurableSet] at hle
  refine hle.trans (liminf_le_liminf (.of_forall fun j => measure_mono ?_))
  exact (subset_iUnion (fun I => cut I ⁻¹' inner G I) I).trans hU.subset

/-- Header and then the rest: if the headers converge, and given the header the finite
readings have asymptotically the law Θ, then the joint law converges. -/
theorem weak_of_layers {μ : ℕ → Measure (X × (ι → E))} (hμ : ∀ j, IsProbabilityMeasure (μ j))
    {q : Measure X} [IsProbabilityMeasure q] (Θ : Kernel X (ι → E)) [IsMarkovKernel Θ]
    (hq : ∀ f : X →ᵇ ℝ, Tendsto (fun j => ∫ z, f z.1 ∂μ j) atTop (𝓝 (∫ x, f x ∂q)))
    (hreg : ∀ (I : Finset ι) (f : (X × (I → E)) →ᵇ ℝ),
      ∀ᵐ x ∂q, ContinuousAt (fun x => ∫ t, f (cut I (x,t)) ∂Θ x) x)
    (hΘ : ∀ (I : Finset ι) (f : (X × (I → E)) →ᵇ ℝ), Tendsto (fun j =>
      ∫ z, (f (cut I z) - ∫ t, f (cut I (z.1,t)) ∂Θ z.1) ∂μ j) atTop (𝓝 0))
    (f : (X × (ι → E)) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f z ∂μ j) atTop (𝓝 (∫ z, f z ∂(q ⊗ₘ Θ))) := by
  let _ := pseudoMetrizableSpacePseudoMetric X
  refine weak_of_cylinders hμ inferInstance (fun I f => ?_) f
  have hfc : Measurable fun z : X × (ι → E) => f (cut I z) :=
    f.continuous.measurable.comp (measurable_cut I)
  let g : X → ℝ := fun x => ∫ t, f (cut I (x,t)) ∂Θ x
  have hg : Measurable g := (hfc.stronglyMeasurable.integral_kernel_prod_right').measurable
  have hgb : ∀ x, ‖g x‖ ≤ ‖f‖ := fun x => by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun t => f.norm_coe_le_norm _)).trans ?_
    simp
  have hw : S03.WeakLimit (fun j => (μ j).map Prod.fst) q := by
    refine ⟨fun j => Measure.isFiniteMeasure_map _ _, inferInstance, fun u => ?_⟩
    have e : ∀ j, ∫ x, u x ∂(μ j).map Prod.fst = ∫ z, u z.1 ∂μ j := fun j =>
      integral_map measurable_fst.aemeasurable u.continuous.measurable.aestronglyMeasurable
    simp only [e]
    exact hq u
  have h1 := finite_varying hw (f := fun _ => g) (g := g) (fun _ => hg) hg ‖f‖ (fun _ => hgb)
    ((hreg I f).mono fun x hx y hy => hx.tendsto.comp hy)
  have e1 : ∀ j, ∫ x, g x ∂(μ j).map Prod.fst = ∫ z, g z.1 ∂μ j := fun j =>
    integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable
  have e2 : ∫ z, f (cut I z) ∂(q ⊗ₘ Θ) = ∫ x, g x ∂q :=
    Measure.integral_compProd (Integrable.of_bound hfc.aestronglyMeasurable ‖f‖
      (.of_forall fun z => f.norm_coe_le_norm _))
  rw [e2]
  simp only [e1] at h1
  have h2 := (hΘ I f).add h1
  rw [zero_add] at h2
  refine h2.congr fun j => ?_
  have hi1 : Integrable (fun z => f (cut I z)) (μ j) := Integrable.of_bound
    hfc.aestronglyMeasurable ‖f‖ (.of_forall fun z => f.norm_coe_le_norm _)
  have hi2 : Integrable (fun z : X × (ι → E) => g z.1) (μ j) := Integrable.of_bound
    (hg.comp measurable_fst).aestronglyMeasurable ‖f‖ (.of_forall fun z => hgb _)
  have e3 := integral_sub hi1 hi2
  change ∫ z, (f (cut I z) - g z.1) ∂μ j + _ = _
  rw [e3, sub_add_cancel]

#print axioms weak_of_cylinders
#print axioms weak_of_layers
end CriticalFK.P564
