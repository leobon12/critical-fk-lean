import CriticalFK.P208Selection
import CriticalFK.P206Coding
import CriticalFK.P206Product
import Mathlib.Probability.Kernel.Representation

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- Realizing only the second conditional sample by an independent uniform
variable preserves the complete joint law. -/
theorem sampled_conditional_pair_law {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    (L : Kernel X Z) [IsSFiniteKernel L]
    {f : X → unitInterval → Z} (hf : Measurable (Function.uncurry f))
    (hlaw : ∀ x, volume.map (f x) = L x) :
    ((μ.compProd K).prod volume).map
      (fun x : (X × Y) × unitInterval => (x.1.1, (x.1.2, f x.1.1 x.2))) =
        μ.compProd (K.prod L) := by
  have hm : Measurable
      (fun x : (X × Y) × unitInterval => (x.1.1, (x.1.2, f x.1.1 x.2))) :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (hf.comp (measurable_fst.fst.prodMk measurable_snd)))
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hA.preimage hm),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (hA.preimage hm)),
    Measure.compProd_apply hA]
  apply lintegral_congr
  intro x
  rw [Kernel.prod_apply, Measure.prod_apply (hA.preimage measurable_prodMk_left)]
  apply lintegral_congr
  intro y
  rw [← hlaw x, Measure.map_apply hf.of_uncurry_left
    ((hA.preimage measurable_prodMk_left).preimage measurable_prodMk_left)]
  rfl

/-- A single fixed uniform seed gives a measurable representative of any
joint almost-sure relation between conditional copies. No measurable
structure on the quotient by that relation is needed. -/
theorem measurable_representative_of_conditional_pairs {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsMarkovKernel K]
    (R : X → Y → Y → Prop)
    (hR : ∀ᵐ x ∂μ.compProd (K.prod K), R x.1 x.2.1 x.2.2) :
    ∃ F : X → Y, Measurable F ∧ ∀ᵐ x ∂μ.compProd K, R x.1 x.2 (F x.1) := by
  obtain ⟨f, hf, hlaw⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  have hm : Measurable
      (fun x : (X × Y) × unitInterval => (x.1.1, (x.1.2, f x.1.1 x.2))) :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (hf.comp (measurable_fst.fst.prodMk measurable_snd)))
  rw [← sampled_conditional_pair_law μ K K hf hlaw] at hR
  have hp := ae_of_ae_map hm.aemeasurable hR
  have hs : ∀ᵐ x ∂(volume : Measure unitInterval).prod (μ.compProd K),
      R x.2.1 x.2.2 (f x.2.1 x.1) := by
    rw [← Measure.prod_swap] at hp
    exact ae_of_ae_map measurable_swap.aemeasurable hp
  obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod hs).exists
  exact ⟨fun x => f x u, hf.of_uncurry_right, hu⟩

/-- The measurable-selection part of determination, isolated from the
penetration argument. The premise is the actual joint conditional-copy law. -/
theorem wallMapSpec_of_joint_sameSystem (hb : S10.U6_1b) (p : Bool)
    (h : ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
      SameSystem x.2.1 x.2.2) : ∃ F, WallMapSpec p F := by
  let := P206.wall_standardBorel
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
    rw [← (hb p).1.2.1]
    infer_instance
  obtain ⟨F, hF, hsame⟩ := measurable_representative_of_conditional_pairs auxiliaryLaw
    (wallKernel p) (fun _ => SameSystem) h
  rw [(hb p).2.1.2] at hsame
  exact (exists_wallMapSpec_iff_original hb p).mpr ⟨F, hF, hsame⟩

/-- The remaining analytic obligation is equality of the physical systems
under their joint conditional-copy law. All selection and atom claims follow. -/
theorem U6_1h_iff_joint_sameSystem (hb : S10.U6_1b) :
    S10.U6_1h ↔ ∀ p : Bool,
      ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
        SameSystem x.2.1 x.2.2 := by
  let : IsProbabilityMeasure auxiliaryLaw := by
    let : IsProbabilityMeasure (preliminaryLaw false) := (hb false).1.1
    rw [← (hb false).1.2.1]
    infer_instance
  constructor
  · intro hh p
    let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
    have hg := (hh p).1.2.1
    rw [← (hb p).2.1.2] at hg
    filter_upwards [P206.ae_conditional_product_left (η := wallKernel p) hg,
      P206.ae_conditional_product_right (κ := wallKernel p) hg] with x hleft hright
    exact sameSystem_trans hleft (sameSystem_symm hright)
  · intro h
    apply (U6_1h_iff_wallMapSpec hb).mpr
    intro p
    exact Classical.epsilon_spec (wallMapSpec_of_joint_sameSystem hb p (h p))

end CriticalFK.P208
