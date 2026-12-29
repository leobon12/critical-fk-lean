import CriticalFK.P495ObservationKernel

/-! P495: three observations, with a prescribed lift of the source mark law. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

theorem triple_observations {M X Y Z : Type}
    [MeasurableSpace M] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [PseudoMetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [StandardBorelSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (m : Measure M) [IsProbabilityMeasure m] {v : M → Fin 3 → X} (hv : Measurable v)
    (hm : m.map v = Measure.pi (fun _ : Fin 3 => μ))
    {f : X → Z} (hf : Measurable f) {g : Y → Z} (hg : Measurable g)
    {ε : ℝ} (hε : 0 < ε) (h : levyProkhorovEDist (μ.map f) (ν.map g) < ENNReal.ofReal ε) :
    ∃ Q : Measure (M × (Fin 3 → Y)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = m ∧ Q.map Prod.snd = Measure.pi (fun _ : Fin 3 => ν) ∧
      Q {p | ∃ i, 3 * ε ≤ dist (f (v p.1 i)) (g (p.2 i))} ≤ ENNReal.ofReal (12 * ε) := by
  obtain ⟨R, hR, h₀, h₁, hb⟩ := couple_observations μ ν hf hg hε h
  have hB : MeasurableSet {p : X × Y | 3 * ε ≤ dist (f p.1) (g p.2)} :=
    measurableSet_le measurable_const ((hf.comp measurable_fst).dist (hg.comp measurable_snd))
  obtain ⟨T, hT, ht₀, ht₁, htb⟩ := triple_coupling h₀ h₁ hB hb
  obtain ⟨Q, hQ, hq₀, hq₁, hq⟩ := lift_observation_coupling hv (ht₀.trans hm.symm) ht₁
  refine ⟨Q, hQ, hq₀, hq₁, ?_⟩
  have hM : MeasurableSet {p : (Fin 3 → X) × (Fin 3 → Y) |
      ∃ i, 3 * ε ≤ dist (f (p.1 i)) (g (p.2 i))} := by
    simp only [setOf_exists]
    refine MeasurableSet.iUnion fun i => ?_
    exact measurableSet_le measurable_const
      ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).dist
        (hg.comp ((measurable_pi_apply i).comp measurable_snd)))
  have he := congrArg (fun N : Measure ((Fin 3 → X) × (Fin 3 → Y)) =>
    N {p | ∃ i, 3 * ε ≤ dist (f (p.1 i)) (g (p.2 i))}) hq
  rw [Measure.map_apply (hv.prodMap measurable_id) hM] at he
  change Q {p | ∃ i, 3 * ε ≤ dist (f (v p.1 i)) (g (p.2 i))} = _ at he
  rw [he]
  have hc : (3 : ℝ≥0∞) * ENNReal.ofReal (4 * ε) = ENNReal.ofReal (12 * ε) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [hc] at htb
  exact htb

theorem triple_observations_kernel {A M X Y Z : Type}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [PseudoMetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [StandardBorelSpace Z]
    (ρ : Measure A) [SFinite ρ] (μ : Measure X) [IsProbabilityMeasure μ]
    (m : Measure M) [IsProbabilityMeasure m] {v : M → Fin 3 → X} (hv : Measurable v)
    (hm : m.map v = Measure.pi (fun _ : Fin 3 => μ))
    (κ : Kernel A Y) [IsMarkovKernel κ]
    (τ : Kernel A (Fin 3 → Y)) [IsMarkovKernel τ]
    (hτ : ∀ a, τ a = Measure.pi (fun _ : Fin 3 => κ a))
    {f : A → X → Z} (hf : Measurable (fun q : A × X => f q.1 q.2))
    {g : A → Y → Z} (hg : Measurable (fun q : A × Y => g q.1 q.2))
    {E : Set A} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a ∈ E, levyProkhorovEDist (μ.map (f a)) ((κ a).map (g a)) < ENNReal.ofReal ε) :
    ∃ (Γ : Kernel A (M × (Fin 3 → Y))) (hΓ : IsMarkovKernel Γ), ∀ᵐ a ∂ρ,
      (Γ a).map Prod.fst = m ∧ (Γ a).map Prod.snd = τ a ∧
        (a ∈ E → Γ a {p | ∃ i, 3 * ε ≤ dist (f a (v p.1 i)) (g a (p.2 i))} ≤
          ENNReal.ofReal (12 * ε)) := by
  let B : Set (A × (M × (Fin 3 → Y))) :=
    {p | ∃ i, 3 * ε ≤ dist (f p.1 (v p.2.1 i)) (g p.1 (p.2.2 i))}
  have hB : MeasurableSet B := by
    simp only [B, setOf_exists]
    refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
    exact (hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp (hv.comp measurable_snd.fst)))).dist
      (hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)))
  let C : Set (A × ProbabilityMeasure (M × (Fin 3 → Y))) :=
    {p | p.1 ∈ E → (p.2 : Measure (M × (Fin 3 → Y))) {z | (p.1, z) ∈ B} ≤
      ENNReal.ofReal (12 * ε)}
  have hC : MeasurableSet C := (hE.preimage measurable_fst).imp
    (measurableSet_le (probability_section_measurable hB) measurable_const)
  exact select_coupling_kernel ρ measurable_fst measurable_snd (Kernel.const _ m) τ hC
    (ae_of_all _ fun a => by
      by_cases ha : a ∈ E
      · obtain ⟨Q, hQ, h₀, h₁, hb⟩ := triple_observations μ (κ a) m hv hm
          (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) hε (h a ha)
        exact ⟨Q, hQ, h₀, h₁.trans (hτ a).symm, fun _ => hb⟩
      · exact ⟨m.prod (τ a), inferInstance, by simp, by simp, fun h => (ha h).elim⟩)

#print axioms triple_observations
#print axioms triple_observations_kernel
end CriticalFK.P495
