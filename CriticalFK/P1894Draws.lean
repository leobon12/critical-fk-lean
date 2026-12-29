import CriticalFK.P1894Draw

/-! P1894: independent draws of finitely many pools, written with one list of seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

variable {X I : Type} [MeasurableSpace X] [Fintype I] {P Q : I → SeedKey → X → Prop}

/-- All pools from all seeds. -/
def tiltedAll (P Q : I → SeedKey → X → Prop) (r : X × (I → Seeds)) : I → Seeds := fun i => tilted (P i) (Q i) (r.1,r.2 i)

omit [Fintype I] in
theorem tiltedAll_measurable (hP : ∀ i k, MeasurableSet {x | P i k x}) (hQ : ∀ i k, MeasurableSet {x | Q i k x}) : Measurable (tiltedAll P Q) :=
  measurable_pi_iff.2 fun i => (tilted_measurable (hP i) (hQ i)).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem draws_law (μ : Measure X) [IsProbabilityMeasure μ] (D : I → Kernel X Seeds) [∀ i, IsMarkovKernel (D i)]
    (hP : ∀ i k, MeasurableSet {x | P i k x}) (hQ : ∀ i k, MeasurableSet {x | Q i k x})
    (hD : ∀ i x, D i x = seedsLaw.map fun s => tilted (P i) (Q i) (x,s)) :
    μ ⊗ₘ piKernel D = (μ.prod (Measure.pi fun _ : I => seedsLaw)).map fun r => (r.1,tiltedAll P Q r) := by
  have mθ := tiltedAll_measurable hP hQ
  have m2 : Measurable fun r : X × (I → Seeds) => (r.1,tiltedAll P Q r) := measurable_fst.prodMk mθ
  have s1 : ∀ x, piKernel D x = (Measure.pi fun _ : I => seedsLaw).map fun s => tiltedAll P Q (x,s) := fun x => by
    have hi : ∀ i, IsProbabilityMeasure (seedsLaw.map fun s => tilted (P i) (Q i) (x,s)) := fun i => by rw [← hD]; infer_instance
    have e : piKernel D x = Measure.pi fun i => seedsLaw.map fun s => tilted (P i) (Q i) (x,s) := by
      change Measure.pi (fun i => D i x) = _
      exact congrArg Measure.pi (funext fun i => hD i x)
    rw [e]
    exact (Measure.pi_map_pi (μ := fun _ : I => seedsLaw) (f := fun i s => tilted (P i) (Q i) (x,s))
      fun i => ((tilted_measurable (hP i) (hQ i)).comp measurable_prodMk_left).aemeasurable).symm
  ext A hA
  rw [Measure.compProd_apply hA, Measure.map_apply m2 hA, Measure.prod_apply (m2 hA)]
  refine lintegral_congr fun x => ?_
  rw [s1]
  exact Measure.map_apply (mθ.comp measurable_prodMk_left) (measurable_prodMk_left hA)

end CriticalFK.P1894
