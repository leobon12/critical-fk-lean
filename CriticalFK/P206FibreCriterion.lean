import CriticalFK.P206ConditionalRigidity
import IGBlueprint.Lib.N27_4_CutFiber
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! Disintegrate a measurable conclusion through one geometric mark.
The hypotheses checked within a fixed mark need not be jointly measurable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P206

theorem coarsen_kernel_joint
    {X A Y : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] {a : X → A} (ha : Measurable a)
    (K : Kernel X Y) [IsMarkovKernel K] :
    (μ.compProd K).map (fun x => (a x.1, x.2)) =
      (μ.map a).compProd (K ∘ₖ condDistrib id a μ) := by
  let L := condDistrib id a μ
  have hL : (μ.map a).compProd L = μ.map (fun x => (a x, x)) :=
    compProd_map_condDistrib ha.aemeasurable measurable_id.aemeasurable
  have hJ : ((μ.map a).compProd L).compProd (Kernel.prodMkLeft A K) =
      (μ.compProd K).map (fun x => ((a x.1, x.1), x.2)) := by
    rw [hL]
    ext S hS
    rw [Measure.compProd_apply hS,
      lintegral_map (g := fun x => (a x, x))
        (Kernel.measurable_kernel_prodMk_left hS) (ha.prodMk measurable_id),
      Measure.map_apply (f := fun x : X × Y => ((a x.1, x.1), x.2))
        ((ha.comp measurable_fst).prodMk measurable_fst |>.prodMk measurable_snd) hS,
      Measure.compProd_apply]
    rfl
    exact hS.preimage ((ha.comp measurable_fst).prodMk measurable_fst |>.prodMk measurable_snd)
  have he := congrArg (fun ν : Measure ((A × X) × Y) =>
    ν.map (fun x => (x.1.1, x.2))) hJ
  rw [Measure.map_map (f := fun x : X × Y => ((a x.1, x.1), x.2))
    (g := fun x : (A × X) × Y => (x.1.1, x.2)) (measurable_fst.fst.prodMk measurable_snd)
    (((ha.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd)] at he
  rw [← Measure.compProd_assoc] at he
  rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd)
    MeasurableEquiv.prodAssoc.symm.measurable] at he
  have hmap : (fun x : A × (X × Y) => (x.1, x.2.2)) =
      Prod.map id Prod.snd := rfl
  change ((μ.map a).compProd (L ⊗ₖ Kernel.prodMkLeft A K)).map
    (fun x => (x.1, x.2.2)) = _ at he
  rw [hmap, ← Measure.compProd_map measurable_snd] at he
  have hk : (L ⊗ₖ Kernel.prodMkLeft A K).map Prod.snd = K ∘ₖ L := by
    simpa only [Kernel.snd_eq] using Kernel.snd_compProd_prodMkLeft L K
  rw [hk] at he
  exact he.symm

theorem ae_of_fixed_mark_criterion
    {X A Y : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace A]
    [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {a : X → A} (ha : Measurable a)
    (K : Kernel X Y) [IsMarkovKernel K]
    (ν : Measure A) [SFinite ν] (L : Kernel A Y) [IsMarkovKernel L]
    (hac : (μ.compProd K).map (fun x => (a x.1, x.2)) ≪ ν.compProd L)
    {G : A → Prop} (hG : ∀ᵐ b ∂ν, G b)
    {Γ : X → Prop} (hΓ : ∀ᵐ x ∂μ, Γ x)
    {C : Set X} (hC : MeasurableSet C)
    (hcriterion : ∀ b, G b → ∀ η : Measure X, IsProbabilityMeasure η →
      (∀ᵐ x ∂η, a x = b ∧ Γ x) →
      ((η.compProd K).map Prod.snd ≪ L b) → ∀ᵐ x ∂η, x ∈ C) :
    ∀ᵐ x ∂μ, x ∈ C := by
  let J := condDistrib id a μ
  have hj := coarsen_kernel_joint μ ha K
  rw [hj] at hac
  have hbase : μ.map a ≪ ν := Measure.absolutelyContinuous_of_compProd hac
  have hker : ∀ᵐ b ∂μ.map a, (K ∘ₖ J) b ≪ L b := hac.kernel_of_compProd
  have hfib := IGBlueprint.Lib.N27_4.ae_condDistrib_id_eq (P := μ) ha
    (g := id) measurable_id Function.injective_id
  have hg := IGBlueprint.Lib.N27_4.ae_ae_condDistrib_id ha.aemeasurable hΓ
  have hconcl : ∀ᵐ b ∂μ.map a, ∀ᵐ x ∂J b, x ∈ C := by
    filter_upwards [hbase.ae_le hG, hker, hfib, hg] with b hb hk hf hg'
    apply hcriterion b hb (J b) inferInstance (hf.and hg')
    change ((J b).compProd K).snd ≪ L b
    rw [Measure.snd_compProd]
    exact hk
  have hfull : ∀ᵐ x ∂(μ.map a).compProd J, x.2 ∈ C :=
    (Measure.ae_compProd_iff (measurable_snd hC)).mpr hconcl
  rw [compProd_map_condDistrib ha.aemeasurable measurable_id.aemeasurable] at hfull
  exact ae_of_ae_map (ha.prodMk measurable_id).aemeasurable hfull

end CriticalFK.P206
