import CriticalFK.ST3Loops
import CriticalFK.P12Counting

/-! Useful bridges and edge cases for later ST1/ST2 assembly. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST3

/-- An explicitly inhabited nonempty graph space. -/
def singletonGraph : DistanceGraph :=
  {({ first := (OnePoint.infty : Sphere), second := (OnePoint.infty : Sphere), height := 0 } : GraphPoint)}

/-- Finite multisets retain duplicates. No simplicity is required here. -/
def finiteCollection (m : Multiset NonconstantLoop) : LoopCollection where
  multiplicity a := m.count a
  locallyFinite ε hε := by
    classical
    exact m.toFinset.finite_toSet.subset (fun a ha => by simpa using ha.2)

theorem finiteCollection_multiplicity (m : Multiset NonconstantLoop) (a : NonconstantLoop) :
    (finiteCollection m).multiplicity a = m.count a := by
  rfl


theorem duplicate_retained (a : NonconstantLoop) :
    (finiteCollection {a, a}).multiplicity a = 2 := by
  simp [finiteCollection]


theorem empty_matches_iff (ε : ℝ) (Γ : LoopCollection) :
    EpsilonMatching ε Γ emptyCollection ↔
      ∀ i : Occurrence Γ, (occurrenceLoop i).diameter ≤ ε := by
  haveI : IsEmpty (Occurrence emptyCollection) := ⟨fun i => Nat.not_lt_zero _ i.property⟩
  constructor
  · rintro ⟨M, hM⟩ i
    apply hM.2.1 i
    intro hi
    exact isEmptyElim (M.equiv ⟨i, hi⟩).val
  · intro h
    let M : PartialMatching Γ emptyCollection := ⟨∅, ∅, Equiv.equivOfIsEmpty _ _⟩
    exact ⟨M, (fun i => False.elim i.property), (fun i _ => h i), (fun j => isEmptyElim j)⟩


/-- Quantitative comparison with the EXACT page 4 tolerance. -/
theorem epsilonMatching_dist_le (ε : ℝ) (hε : 0 ≤ ε) (Γ Δ : LoopCollection)
    (h : EpsilonMatching ε Γ Δ) : collectionDist Γ Δ ≤ ε := by
  exact P12.epsilon_dist_le ε hε Γ Δ h


theorem dist_lt_epsilonMatching (ε : ℝ) (Γ Δ : LoopCollection)
    (h : collectionDist Γ Δ < ε) : EpsilonMatching (2 * ε) Γ Δ := by
  exact P12.dist_lt_matching ε Γ Δ h


/-- Borel counting observables, including all nonnegative measurable tests. -/
theorem loopSum_measurable (f : Loop → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun Γ => loopSum Γ f) := by
  letI := P12.loop_complete
  letI := P12.loop_secondCountable
  borelize (P12.Config P12.loopWeight) (P12.Pos P12.loopWeight)
  have hzero : P12.loopWeight.w (loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))) = 0 := by
    change (loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))).diameter = 0
    rw [Loop.diameter, trace_loopOf]
    change Metric.diam (Set.range fun _ : LoopCircle => (OnePoint.infty : Sphere)) = 0
    rw [Set.range_const, Metric.diam_singleton]
  have h := P12.config_sum_measurable (W := P12.loopWeight) _ hzero
    (fun a => f a.val) (hf.comp continuous_subtype_val.measurable)
  exact h.comp P12.collectionIsometry.continuous.measurable


theorem loop_polish : PolishSpace Loop := by
  letI := P12.loop_complete
  letI := P12.loop_secondCountable
  infer_instance


/-- The topology on all compacts restricts to the stated ordinary Hausdorff
topology on nonempty compacts. -/
theorem nonempty_compact_inclusion :
    IsEmbedding (fun K : DistanceGraph => K.toCompacts) := by
  exact TopologicalSpace.NonemptyCompacts.isUniformEmbedding_toCompacts.isEmbedding


theorem empty_compact_isolated : IsOpen ({⊥} : Set CompactSet) := by
  have he : (fun K : CompactSet => K.toCloseds) ⁻¹' {⊥} = ({⊥} : Set CompactSet) := by
    ext K
    change K.toCloseds = ⊥ ↔ K = ⊥
    constructor
    · intro h
      apply SetLike.coe_injective
      exact congrArg (fun L : TopologicalSpace.Closeds GraphPoint => (L : Set GraphPoint)) h
    · rintro rfl
      rfl
  rw [← he]
  exact TopologicalSpace.Closeds.isClopen_singleton_bot.isOpen.preimage
    TopologicalSpace.Compacts.continuous_toCloseds


end CriticalFK.ST3
