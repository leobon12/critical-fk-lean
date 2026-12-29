import CriticalFK.P1695Defs

/-! P1695: closed sets which exhaust a Borel set of full mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695

theorem exhaust {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) (h : ∀ᵐ x ∂ν, x ∈ A) :
    ∃ Γ : ℕ → Set X, (∀ r, IsClosed (Γ r) ∧ Γ r ⊆ A) ∧ Monotone Γ ∧ ∀ᵐ x ∂ν, ∃ r, x ∈ Γ r := by
  have h1 : ∀ r : ℕ, ∃ F ⊆ A, IsClosed F ∧ ν (A \ F) < ((r : ℝ≥0∞) + 1)⁻¹ := fun r =>
    hA.exists_isClosed_sdiff_lt (measure_ne_top _ _) (by simp)
  choose F f1 f2 f3 using h1
  refine ⟨accumulate F, fun r => ⟨?_, iUnion₂_subset fun i _ => f1 i⟩, monotone_accumulate, ?_⟩
  · exact (finite_Iic r).isClosed_biUnion fun i _ => f2 i
  · have h2 : ν (A \ ⋃ r, F r) = 0 := by
      refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun r : ℕ => ((r : ℝ≥0∞) + 1)⁻¹) ?_ fun r => ?_) bot_le
      · exact ((ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)).congr fun i => by simp
      · exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion F r))).trans (f3 r).le
    filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 h2] with x x1 x2
    by_contra hx
    push Not at hx
    exact x2 ⟨x1, fun h => by
      obtain ⟨r, hr⟩ := mem_iUnion.1 h
      exact hx r (subset_accumulate hr)⟩

end CriticalFK.P1695
