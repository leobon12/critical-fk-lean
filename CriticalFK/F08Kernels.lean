import CriticalFK.F08Definitions

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.F08

section Parameter
variable {A U G : Type} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace G]

 theorem readKernel_apply (κ : Kernel A U) [IsMarkovKernel κ]
    (g : A × U → G) (hg : Measurable g) (a : A) :
    readKernel κ g a = (κ a).map (fun u => (g (a, u), u)) := by
  rw [readKernel, Kernel.map_apply _ (hg.prodMk measurable_snd), Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (hg.prodMk measurable_snd) measurable_prodMk_left]
  rfl

theorem parametric_disintegration [StandardBorelSpace U] [Nonempty U]
    [StandardBorelSpace G] (κ : Kernel A U) [IsMarkovKernel κ]
    (g : A × U → G) (hg : Measurable g) (a : A) :
    (κ a).map (fun u => (g (a, u), u)) =
      ((κ a).map (fun u => g (a, u))) ⊗ₘ
        (posterior κ g hg).comap (fun y => (a, y)) measurable_prodMk_left := by
  letI := readKernel_markov κ g hg
  have hm : Measurable (fun u => (g (a, u), u)) :=
    (hg.prodMk measurable_snd).comp measurable_prodMk_left
  have hfst : (readKernel κ g).fst a = (κ a).map (fun u => g (a, u)) := by
    rw [Kernel.fst_apply, readKernel_apply κ g hg, Measure.map_map measurable_fst hm]
    rfl
  rw [← readKernel_apply κ g hg, ← hfst]
  ext B hB
  have hd : (readKernel κ g).fst ⊗ₖ posterior κ g hg = readKernel κ g := by
    unfold posterior
    exact (readKernel κ g).disintegrate _
  conv_lhs => rw [← hd]
  rw [Kernel.compProd_apply hB, Measure.compProd_apply hB]
  rfl
end Parameter

section Products
variable {ι : Type} [Fintype ι] {S U : ι → Type}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (U i)]

 theorem unpair_product (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (κ : ∀ i, Kernel (S i) (U i)) [∀ i, IsMarkovKernel (κ i)] :
    (Measure.pi (fun i => ν i ⊗ₘ κ i)).map
        (fun z => ((fun i => (z i).1), fun i => (z i).2)) =
      (Measure.pi ν) ⊗ₘ piKernel
        (fun i => (κ i).comap (fun s => s i) (measurable_pi_apply i)) := by
  have hc : IGBlueprint.Lib.N5_3.coordinateKernel κ =
      piKernel (fun i => (κ i).comap (fun s => s i) (measurable_pi_apply i)) := by
    ext s B hB
    simp [IGBlueprint.Lib.N5_3.coordinateKernel, piKernel, Measure.infinitePi_eq_pi]
  have h := IGBlueprint.Lib.N5_3.compProd_coordinateKernel ν κ
  rw [Measure.infinitePi_eq_pi, hc, Measure.infinitePi_eq_pi] at h
  have hu : Measurable (fun z : ∀ i, S i × U i =>
      ((fun i => (z i).1), fun i => (z i).2)) :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd)
  have hz : Measurable (fun z : (∀ i, S i) × (∀ i, U i) => fun i => (z.1 i, z.2 i)) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hh := congrArg (fun M => M.map (fun z : ∀ i, S i × U i =>
    ((fun i => (z i).1), fun i => (z i).2))) h
  rw [Measure.map_map hu hz] at hh
  change (Measure.map id _) = _ at hh
  rw [Measure.map_id] at hh
  exact hh.symm

theorem independent_pairs [∀ i, StandardBorelSpace (U i)] [∀ i, Nonempty (U i)]
    (μ : ∀ i, Measure (S i × U i)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun z => ((fun i => (z i).1), fun i => (z i).2)) =
      (Measure.pi (fun i => (μ i).fst)) ⊗ₘ
        priorKernel μ (fun i s => s i) (fun i => measurable_pi_apply i) := by
  have h := unpair_product (fun i => (μ i).fst) (fun i => (μ i).condKernel)
  simpa only [Measure.disintegrate, priorKernel] using h

/-- A finite product of separate disintegrations, without any Borel-space hypothesis. -/
theorem product_disintegration (ν : ∀ i, Measure (U i))
    [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, U i → S i) (hf : ∀ i, Measurable (f i))
    (κ : ∀ i, Kernel (S i) (U i)) [∀ i, IsMarkovKernel (κ i)]
    (hκ : ∀ i, (ν i).map (fun u => (f i u, u)) = (ν i).map (f i) ⊗ₘ κ i) :
    (Measure.pi ν).map (fun u => ((fun i => f i (u i)), u)) =
      (Measure.pi (fun i => (ν i).map (f i))) ⊗ₘ
        piKernel (fun i => (κ i).comap (fun s => s i) (measurable_pi_apply i)) := by
  haveI : ∀ i, IsProbabilityMeasure ((ν i).map (f i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).2 inferInstance
  rw [← unpair_product (fun i => (ν i).map (f i)) κ]
  simp_rw [← hκ]
  have hm : ∀ i, Measurable (fun u => (f i u, u)) := fun i => (hf i).prodMk measurable_id
  rw [← Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  rw [Measure.map_map]
  · rfl
  · exact (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd)
  · exact measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i)
end Products

section Independence
variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
    {S U I G : ι → Type} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSpace (I i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, StandardBorelSpace (U i)]
    [∀ i, Nonempty (U i)] [∀ i, StandardBorelSpace (G i)]

theorem posterior_independence
    (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i))
    (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i))
    (e : ∀ i, X → I i) (he : ∀ i, Measurable (e i)) (z : X × (∀ i, G i)) :
    iIndepFun (fun i (u : ∀ i, U i) => u i) (posteriorKernel μ g hg p hp e he z) ∧
    ∀ B : ∀ i, Set (U i),
      posteriorKernel μ g hg p hp e he z (Set.univ.pi B) =
        ∏ i, blockPosterior μ g hg i ((p i z.1, e i z.1), z.2 i) (B i) := by
  constructor
  · exact iIndepFun_pi (fun _ => aemeasurable_id)
  · intro B
    exact Measure.pi_pi _ B
end Independence
end CriticalFK.F08
