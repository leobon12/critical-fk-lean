import CriticalFK.P1065Field
import LQGMetric.Prob.CondIndepEv

/-! The product of two disintegrations: its two marginals, and conditional
independence of the two samples given the field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10 P1065

section General
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Conditional probability of an event of the second coordinate. -/
theorem condExp_slice {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y}
    [IsMarkovKernel κ] {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ.compProd κ)⟦E | MeasurableSpace.comap Prod.fst inferInstance⟧ =ᵐ[μ.compProd κ]
      fun x => (κ x.1).real (Prod.mk x.1 ⁻¹' E) := by
  have hm : Measurable fun x : X => (κ x).real (Prod.mk x ⁻¹' E) :=
    (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal
  have hb : ∀ x : X, ‖(κ x).real (Prod.mk x ⁻¹' E)‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
    (LQGMetric.integrable_indOne hE)
    (fun s _ _ => (Integrable.of_bound (hm.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun x => hb x.1)).integrableOn) ?_
    ((hm.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable)
  rintro _ ⟨T, hT, rfl⟩ _
  have hT' : MeasurableSet (Prod.fst ⁻¹' T : Set (X × Y)) := measurable_fst hT
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have h1 : ∫ x in Prod.fst ⁻¹' T, (κ x.1).real (Prod.mk x.1 ⁻¹' E) ∂μ.compProd κ =
      ∫ x in T, (κ x).real (Prod.mk x ⁻¹' E) ∂μ := by
    have h2 : μ = (μ.compProd κ).map Prod.fst := (Measure.fst_compProd μ κ).symm
    conv_rhs => rw [h2]
    rw [setIntegral_map hT hm.aestronglyMeasurable measurable_fst.aemeasurable]
  rw [h1]
  simp only [Measure.real]
  rw [integral_toReal (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
    (ae_of_all _ fun x => measure_lt_top _ _)]
  congr 1
  rw [Measure.compProd_apply (hT'.inter hE), ← lintegral_indicator hT]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [hx]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' (Prod.fst ⁻¹' T ∩ E) = (∅ : Set Y) := by ext y; simp [hx]
    rw [this, measure_empty]

/-- Two samples drawn independently given the first coordinate. -/
theorem condIndep_product {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y}
    {η : Kernel X Z} [IsMarkovKernel κ] [IsMarkovKernel η] :
    LQGMetric.CondIndepEv (MeasurableSpace.comap (Prod.fst : X × (Y × Z) → X) inferInstance)
      (MeasurableSpace.comap (fun y : X × (Y × Z) => (y.1, y.2.1)) inferInstance)
      (MeasurableSpace.comap (fun y : X × (Y × Z) => (y.1, y.2.2)) inferInstance)
      (μ.compProd (κ.prod η)) := by
  rintro _ _ ⟨E, hE, rfl⟩ ⟨F, hF, rfl⟩
  have hE' : MeasurableSet ((fun y : X × (Y × Z) => (y.1, y.2.1)) ⁻¹' E) :=
    (measurable_fst.prodMk measurable_snd.fst) hE
  have hF' : MeasurableSet ((fun y : X × (Y × Z) => (y.1, y.2.2)) ⁻¹' F) :=
    (measurable_fst.prodMk measurable_snd.snd) hF
  filter_upwards [condExp_slice (μ := μ) (κ := κ.prod η) (hE'.inter hF'),
    condExp_slice (μ := μ) (κ := κ.prod η) hE', condExp_slice (μ := μ) (κ := κ.prod η) hF']
    with y h1 h2 h3
  rw [h1, Pi.mul_apply, h2, h3]
  have e1 : Prod.mk y.1 ⁻¹' ((fun y : X × (Y × Z) => (y.1, y.2.1)) ⁻¹' E ∩
      (fun y : X × (Y × Z) => (y.1, y.2.2)) ⁻¹' F) =
      (Prod.mk y.1 ⁻¹' E) ×ˢ (Prod.mk y.1 ⁻¹' F) := rfl
  have e2 : Prod.mk y.1 ⁻¹' ((fun y : X × (Y × Z) => (y.1, y.2.1)) ⁻¹' E) =
      (Prod.mk y.1 ⁻¹' E) ×ˢ (univ : Set Z) := by ext z; simp
  have e3 : Prod.mk y.1 ⁻¹' ((fun y : X × (Y × Z) => (y.1, y.2.2)) ⁻¹' F) =
      (univ : Set Y) ×ˢ (Prod.mk y.1 ⁻¹' F) := by ext z; simp
  rw [e1, e2, e3, Kernel.prod_apply]
  simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul, ENNReal.toReal_mul]

theorem map_left {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y}
    {η : Kernel X Z} [IsMarkovKernel κ] [IsMarkovKernel η] :
    (μ.compProd (κ.prod η)).map (fun y => (y.1, y.2.1)) = μ.compProd κ := by
  conv_rhs => rw [← Kernel.fst_prod κ η, Kernel.fst_eq, Measure.compProd_map measurable_fst]
  rfl

theorem map_right {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y}
    {η : Kernel X Z} [IsMarkovKernel κ] [IsMarkovKernel η] :
    (μ.compProd (κ.prod η)).map (fun y => (y.1, y.2.2)) = μ.compProd η := by
  conv_rhs => rw [← Kernel.snd_prod κ η, Kernel.snd_eq, Measure.compProd_map measurable_snd]
  rfl
end General

abbrev Pair := AuxiliaryField × (WallSystem × WallSystem)
def fstS (y : Pair) : WallSample := (y.1, y.2.1)
def sndS (y : Pair) : WallSample := (y.1, y.2.2)
theorem measurable_fstS : Measurable fstS := measurable_fst.prodMk measurable_snd.fst
theorem measurable_sndS : Measurable sndS := measurable_fst.prodMk measurable_snd.snd

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

theorem disintegrated {ρ : Measure WallSample} [IsProbabilityMeasure ρ]
    (h : ρ.map Prod.fst = auxiliaryLaw) : auxiliaryLaw.compProd ρ.condKernel = ρ := by
  conv_rhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [show ρ.fst = auxiliaryLaw from h]

variable {ρ σ : Measure WallSample} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

instance fullPair_probability : IsProbabilityMeasure (fullPair ρ σ) :=
  inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.compProd _))

theorem fullPair_fst (h : ρ.map Prod.fst = auxiliaryLaw) : (fullPair ρ σ).map fstS = ρ :=
  map_left.trans (disintegrated h)

theorem fullPair_snd (h : σ.map Prod.fst = auxiliaryLaw) : (fullPair ρ σ).map sndS = σ :=
  map_right.trans (disintegrated h)

theorem fullPair_field : (fullPair ρ σ).map Prod.fst = auxiliaryLaw :=
  Measure.fst_compProd _ _

theorem fullPair_condIndep : LQGMetric.CondIndepEv
    (MeasurableSpace.comap (Prod.fst : Pair → AuxiliaryField) inferInstance)
    (MeasurableSpace.comap fstS inferInstance) (MeasurableSpace.comap sndS inferInstance)
    (fullPair ρ σ) := condIndep_product

end CriticalFK.P1207
