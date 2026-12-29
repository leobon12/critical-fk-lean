import IGBlueprint.Lib.N80_4FinSel
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! P495: selection of couplings with an additional measurable constraint. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

theorem select_coupling_kernel {A Y Z W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (ν : Measure A) [SFinite ν] {f : Y → Z} (hf : Measurable f)
    {g : Y → W} (hg : Measurable g)
    (κ₀ : Kernel A Z) [IsMarkovKernel κ₀] (κ₁ : Kernel A W) [IsMarkovKernel κ₁]
    {C : Set (A × ProbabilityMeasure Y)} (hC : MeasurableSet C)
    (h : ∀ᵐ a ∂ν, ∃ (Γ : Measure Y) (hΓ : IsProbabilityMeasure Γ),
      Γ.map f = κ₀ a ∧ Γ.map g = κ₁ a ∧ (a, ⟨Γ, hΓ⟩) ∈ C) :
    ∃ (Γ : Kernel A Y) (hΓ : IsMarkovKernel Γ), ∀ᵐ a ∂ν,
      (Γ a).map f = κ₀ a ∧ (Γ a).map g = κ₁ a ∧ (a, ⟨Γ a, inferInstance⟩) ∈ C := by
  have : StandardBorelSpace (ProbabilityMeasure Y) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  have : Nonempty (ProbabilityMeasure Y) := ⟨⟨Measure.dirac (Classical.arbitrary Y), inferInstance⟩⟩
  let pf : ProbabilityMeasure Y → ProbabilityMeasure Z := fun Γ =>
    ⟨(Γ : Measure Y).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance⟩
  let pg : ProbabilityMeasure Y → ProbabilityMeasure W := fun Γ =>
    ⟨(Γ : Measure Y).map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance⟩
  have hpf : Measurable pf := ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk
  have hpg : Measurable pg := ((Measure.measurable_map g hg).comp measurable_subtype_coe).subtype_mk
  let k₀ : A → ProbabilityMeasure Z := fun a => ⟨κ₀ a, inferInstance⟩
  let k₁ : A → ProbabilityMeasure W := fun a => ⟨κ₁ a, inferInstance⟩
  have hk₀ : Measurable k₀ := κ₀.measurable.subtype_mk
  have hk₁ : Measurable k₁ := κ₁.measurable.subtype_mk
  let R : Set (A × ProbabilityMeasure Y) :=
    {x | pf x.2 = k₀ x.1} ∩ {x | pg x.2 = k₁ x.1} ∩ C
  have hR : MeasurableSet R :=
    ((IGBlueprint.Lib.N80_4Fin.measurableSet_eq_law
      (hpf.comp measurable_snd) (hk₀.comp measurable_fst)).inter
      (IGBlueprint.Lib.N80_4Fin.measurableSet_eq_law
        (hpg.comp measurable_snd) (hk₁.comp measurable_fst))).inter hC
  let _i := upgradeStandardBorel A
  let _j := upgradeStandardBorel (ProbabilityMeasure Y)
  obtain ⟨G, hG, hsel⟩ := IGBlueprint.Lib.N29_12Fin.exists_selection hR.analyticSet ν.toFinite
  rw [ae_toFinite] at hsel
  refine ⟨⟨fun a => (G a : Measure Y), measurable_subtype_coe.comp hG⟩,
    ⟨fun a => (G a).2⟩, ?_⟩
  filter_upwards [hsel, h] with a ha h₁
  obtain ⟨Γ, hΓ, e₀, e₁, hc⟩ := h₁
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := ha ⟨⟨Γ, hΓ⟩, ⟨Subtype.ext e₀, Subtype.ext e₁⟩, hc⟩
  exact ⟨congrArg Subtype.val h₀, congrArg Subtype.val h₁, h₂⟩

theorem probability_section_measurable {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] {B : Set (A × Y)} (hB : MeasurableSet B) :
    Measurable (fun p : A × ProbabilityMeasure Y =>
      (p.2 : Measure Y) {y | (p.1, y) ∈ B}) := by
  let κ : Kernel (A × ProbabilityMeasure Y) Y :=
    ⟨fun p => (p.2 : Measure Y), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun p => p.2.2⟩
  have h : MeasurableSet {p : (A × ProbabilityMeasure Y) × Y | (p.1.1, p.2) ∈ B} :=
    (measurable_fst.fst.prodMk measurable_snd) hB
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) h

#print axioms select_coupling_kernel
#print axioms probability_section_measurable
end CriticalFK.P495
