import CriticalFK.P495KernelSelection
import CriticalFK.P495ObservationCoupling

/-! P495: selecting point couplings for jointly measurable observations. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

theorem couple_observations_kernel {A X Y Z : Type}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [PseudoMetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [StandardBorelSpace Z]
    (ν : Measure A) [SFinite ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel A Y) [IsMarkovKernel κ]
    {f : A → X → Z} (hf : Measurable (fun q : A × X => f q.1 q.2))
    {g : A → Y → Z} (hg : Measurable (fun q : A × Y => g q.1 q.2))
    {E : Set A} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a ∈ E, levyProkhorovEDist (μ.map (f a)) ((κ a).map (g a)) < ENNReal.ofReal ε) :
    ∃ (Γ : Kernel A (X × Y)) (hΓ : IsMarkovKernel Γ), ∀ᵐ a ∂ν,
      (Γ a).map Prod.fst = μ ∧ (Γ a).map Prod.snd = κ a ∧
        (a ∈ E → Γ a {p | 3 * ε ≤ dist (f a p.1) (g a p.2)} ≤ ENNReal.ofReal (4 * ε)) := by
  let B : Set (A × (X × Y)) := {p | 3 * ε ≤ dist (f p.1 p.2.1) (g p.1 p.2.2)}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    ((hf.comp (measurable_fst.prodMk measurable_snd.fst)).dist
      (hg.comp (measurable_fst.prodMk measurable_snd.snd)))
  let C : Set (A × ProbabilityMeasure (X × Y)) :=
    {p | p.1 ∈ E → (p.2 : Measure (X × Y)) {z | (p.1, z) ∈ B} ≤ ENNReal.ofReal (4 * ε)}
  have hC : MeasurableSet C := (hE.preimage measurable_fst).imp
    (measurableSet_le (probability_section_measurable hB) measurable_const)
  obtain ⟨Γ, hΓ, hh⟩ := select_coupling_kernel ν measurable_fst measurable_snd
    (Kernel.const _ μ) κ hC (ae_of_all _ fun a => by
      by_cases ha : a ∈ E
      · obtain ⟨Q, hQ, h₀, h₁, hb⟩ := couple_observations μ (κ a)
          (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) hε (h a ha)
        exact ⟨Q, hQ, h₀, h₁, fun _ => hb⟩
      · exact ⟨μ.prod (κ a), inferInstance, by simp, by simp, fun h => (ha h).elim⟩)
  exact ⟨Γ, hΓ, hh⟩

#print axioms couple_observations_kernel
end CriticalFK.P495
