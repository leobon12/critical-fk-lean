import CriticalFK.P191Couple
import CriticalFK.P493KernelCover

/-! Couplings with the same first marginal share a sample and one uniform. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P493
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  [StandardBorelSpace B]

theorem noise_right (μ : Measure A) (Q : Measure (A × B))
    [IsProbabilityMeasure Q] (hrow : Q.map Prod.fst = μ) :
    ∃ f : A × I → B, Measurable f ∧
      (μ.prod (volume : Measure I)).map (fun z => (z.1, f z)) = Q := by
  haveI : IsProbabilityMeasure (Q.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  obtain ⟨f, hf, hl⟩ := P191.noise (Q := Q.map Prod.swap)
  have hs : (Q.map Prod.swap).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd measurable_swap]
    exact hrow
  rw [hs] at hl
  have he := congrArg (Measure.map Prod.swap) hl
  have hg : Measurable (fun z : A × I => (f z.1 z.2, z.1)) :=
    hf.prodMk measurable_fst
  rw [Measure.map_map measurable_swap hg,
    Measure.map_map measurable_swap measurable_swap] at he
  refine ⟨Function.uncurry f, hf, ?_⟩
  change (μ.prod volume).map (fun z => (z.1, f z.1 z.2)) = Q.map id at he
  exact he.trans Measure.map_id

theorem noise_right_sequence (μ : Measure A) (Q : ℕ → Measure (A × B))
    (hQ : ∀ n, IsProbabilityMeasure (Q n))
    (hrow : ∀ n, (Q n).map Prod.fst = μ) :
    ∃ f : ℕ → A × I → B, (∀ n, Measurable (f n)) ∧
      ∀ n, (μ.prod (volume : Measure I)).map (fun z => (z.1, f n z)) = Q n := by
  have h (n : ℕ) := @noise_right A B _ _ _ μ (Q n) (hQ n) (hrow n)
  choose f hf hl using h
  exact ⟨f, hf, hl⟩

variable {O X Y : Type} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

theorem kernelBad_nullMeasurable (ρ : Measure O) (μ : Measure X)
    {R : Y → Set (O × X)} (hR : ∀ y, NullMeasurableSet (R y) (ρ.prod μ))
    (Q : Measure ((O × X) × Y)) (hrow : Q.map Prod.fst = ρ.prod μ) :
    NullMeasurableSet (kernelBad R) Q := by
  have hq : Measure.QuasiMeasurePreserving Prod.fst Q (ρ.prod μ) :=
    ⟨measurable_fst, by rw [hrow]⟩
  have h (y : Y) : NullMeasurableSet
      ((Prod.fst ⁻¹' R y) ∩ (Prod.snd ⁻¹' {y})) Q :=
    ((hR y).preimage hq).inter (measurable_snd (measurableSet_singleton y)).nullMeasurableSet
  convert NullMeasurableSet.iUnion h using 1
  ext z
  simp only [kernelBad, mem_setOf_eq, mem_iUnion, mem_inter_iff,
    mem_preimage, mem_singleton_iff]
  exact ⟨fun hz => ⟨z.2, hz, rfl⟩, fun ⟨y, hy, he⟩ => he ▸ hy⟩

#print axioms noise_right_sequence
#print axioms kernelBad_nullMeasurable
end CriticalFK.P493
