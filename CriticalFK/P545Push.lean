import CriticalFK.S16DefsSurvey
import CriticalFK.P545Kernel

/-! P545: conditional laws of a function of the output; densities of a law read through a map. General types. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P545

/-- Equal conditional laws of Z give equal conditional laws of h(Z). -/
theorem condDistrib_push {A V F Y W : Type*} [MeasurableSpace A] [MeasurableSpace V] [MeasurableSpace F]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure A} [IsFiniteMeasure μ] {Z : A → Y} (hZ : AEMeasurable Z μ) {v : A → V} (hv : AEMeasurable v μ)
    {f : A → F} (hf : AEMeasurable f μ) {h : Y → W} (hh : Measurable h)
    (e : ∀ᵐ a ∂μ, condDistrib Z v μ (v a) = condDistrib Z f μ (f a)) :
    ∀ᵐ a ∂μ, condDistrib (fun a => h (Z a)) v μ (v a) = condDistrib (fun a => h (Z a)) f μ (f a) := by
  filter_upwards [e, ae_of_ae_map hv (condDistrib_comp hv hZ hh), ae_of_ae_map hf (condDistrib_comp hf hZ hh)]
    with a h0 h1 h2
  rw [Kernel.map_apply _ hh] at h1 h2
  exact h1.trans ((congrArg (Measure.map h) h0).trans h2.symm)

/-- The product rule for readings Z i gives the product rule for h(Z i). -/
theorem products_push {A F Y W : Type*} [MeasurableSpace A] [MeasurableSpace F] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure A} [IsFiniteMeasure μ] {Z : A → ℕ → Y} (hZ : AEMeasurable Z μ) {f : A → F} (hf : AEMeasurable f μ)
    {h : Y → W} (hh : Measurable h) {sep : Finset ℕ → Prop} (e : S16.ProductsGiven μ f Z sep) :
    S16.ProductsGiven μ f (fun a i => h (Z a i)) sep := by
  have hH : Measurable fun z : ℕ → Y => fun i => h (z i) := by fun_prop
  filter_upwards [e, condDistrib_comp hf hZ hH] with x h0 h1 s hs B hB
  have h2 : condDistrib (fun a i => h (Z a i)) f μ x = (condDistrib Z f μ x).map fun z i => h (z i) := by
    rw [← Kernel.map_apply _ hH]; exact h1
  have hm (t : Finset ℕ) : MeasurableSet {z : ℕ → W | ∀ i ∈ t, z i ∈ B i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i (hB i)
  rw [h2, Measure.map_apply hH (hm s)]
  refine (h0 s hs (fun i => h ⁻¹' B i) fun i => hh (hB i)).trans (Finset.prod_congr rfl fun i _ => ?_)
  exact (Measure.map_apply (s := {z : ℕ → W | z i ∈ B i}) hH (measurable_pi_apply i (hB i))).symm

theorem map_withDensity_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) {g : A → B}
    (hg : Measurable g) {d : B → ℝ≥0∞} (hd : Measurable d) :
    (μ.map g).withDensity d = (μ.withDensity fun a => d (g a)).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hg hs), setLIntegral_map hs hd hg]

end CriticalFK.P545
