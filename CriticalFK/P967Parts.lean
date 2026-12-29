import CriticalFK.P574Tight
import Mathlib.Analysis.SpecificLimits.Basic

/-! P967: tightness of image laws from tightness of a base coordinate and compact containment
of countably many further coordinates, each only from some index on. The map need not be
measurable: then the image is one fixed Dirac mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P967

/-- The values of `f j` lie in one compact set, up to small (outer) measure, from some `j` on. -/
def Held {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y] (μ : ℕ → Measure X)
    (f : ℕ → X → Y) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ S, IsCompact S ∧ ∀ᶠ j in atTop, μ j {x | f j x ∉ S} ≤ η

variable {X E B : Type} [MeasurableSpace X]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

omit [BorelSpace E] [T2Space E] in
/-- One further coordinate, for ALL indices with a measurable map. -/
theorem held_all {N : Type} [TopologicalSpace N] (μ : ℕ → Measure X)
    (g : ℕ → X → E) (hs : ∀ j, IsTightMeasureSet {(μ j).map (g j)})
    (node : E → N) (hn : Continuous node) (h : Held μ fun j x => node (g j x))
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ S, IsCompact S ∧ ∀ j, AEMeasurable (g j) (μ j) → μ j {x | node (g j x) ∉ S} ≤ η := by
  obtain ⟨S, hS, he⟩ := h η hη
  obtain ⟨J, hJ⟩ := eventually_atTop.1 he
  have h1 := fun j => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hs j) η hη
  choose K hK hKm using h1
  refine ⟨S ∪ ⋃ j ∈ Finset.range J, node '' K j,
    hS.union ((Finset.range J).isCompact_biUnion fun j _ => (hK j).image hn), fun j hj => ?_⟩
  rcases le_or_gt J j with h2 | h2
  · exact (measure_mono (by exact fun x hx hxS => hx (Or.inl hxS))).trans (hJ j h2)
  · calc μ j {x | node (g j x) ∉ S ∪ ⋃ j ∈ Finset.range J, node '' K j}
        ≤ μ j (g j ⁻¹' (K j)ᶜ) := measure_mono fun x hx hxK => hx (Or.inr
          (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 h2, g j x, hxK, rfl⟩))
      _ ≤ (μ j).map (g j) (K j)ᶜ := Measure.le_map_apply hj _
      _ ≤ η := hKm j _ rfl

theorem tight_of_parts {ι : Type} [Countable ι] {N : ι → Type} [∀ i, TopologicalSpace (N i)]
    (μ : ℕ → Measure X) (g : ℕ → X → E) (hs : ∀ j, IsTightMeasureSet {(μ j).map (g j)})
    (base : E → B) (hbase : Continuous base) (node : ∀ i, E → N i)
    (hnode : ∀ i, Continuous (node i))
    (hcomp : ∀ (C : Set B) (S : ∀ i, Set (N i)), IsCompact C → (∀ i, IsCompact (S i)) →
      IsCompact {e | base e ∈ C ∧ ∀ i, node i e ∈ S i})
    (hb : IsTightMeasureSet (range fun j => ((μ j).map (g j)).map base))
    (hn : ∀ i, Held μ fun j x => node i (g j x)) :
    IsTightMeasureSet (range fun j => (μ j).map (g j)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨C, hC, hCm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hb _ hε2
  obtain ⟨e, he, hes⟩ := ENNReal.exists_pos_sum_of_countable' hε2.ne' ι
  choose S hS hSm using fun i => held_all μ g hs (node i) (hnode i) (hn i) (e i) (he i)
  let K := {e | base e ∈ C ∧ ∀ i, node i e ∈ S i}
  have hK : IsCompact K := hcomp C S hC hS
  have hD : ∃ D : Set E, IsCompact D ∧ ∀ j, ¬ AEMeasurable (g j) (μ j) → (μ j).map (g j) Dᶜ = 0 := by
    by_cases hall : ∀ j, AEMeasurable (g j) (μ j)
    · exact ⟨∅, isCompact_empty, fun j hj => absurd (hall j) hj⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hE : Nonempty E := by
        by_contra hE
        rw [not_nonempty_iff] at hE
        have : IsEmpty X := ⟨fun x => hE.elim (g i x)⟩
        exact hi (measurable_of_empty _).aemeasurable
      refine ⟨{Classical.ofNonempty}, isCompact_singleton, fun j hj => ?_⟩
      have h0 : μ j ≠ 0 := fun h => hj (h ▸ aemeasurable_zero_measure)
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hj h0,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
  obtain ⟨D, hDc, hDm⟩ := hD
  refine ⟨K ∪ D, hK.union hDc, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  by_cases hj : AEMeasurable (g j) (μ j)
  · refine (measure_mono (compl_subset_compl.2 subset_union_left)).trans ?_
    rw [Measure.map_apply_of_aemeasurable hj hK.measurableSet.compl]
    have h1 : g j ⁻¹' Kᶜ ⊆ (g j ⁻¹' (base ⁻¹' Cᶜ)) ∪ ⋃ i, {x | node i (g j x) ∉ S i} := by
      intro x hx
      by_contra hc
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_or,
        not_not, not_exists] at hc
      exact hx ⟨hc.1, hc.2⟩
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ?_ ((measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum fun i => hSm i j hj).trans hes.le))).trans (ENNReal.add_halves ε).le
    refine (Measure.le_map_apply hj _).trans ?_
    refine (Measure.le_map_apply hbase.measurable.aemeasurable _).trans ?_
    exact hCm _ ⟨j, rfl⟩
  · refine (measure_mono (compl_subset_compl.2 subset_union_right)).trans ?_
    rw [hDm j hj]
    exact zero_le

end CriticalFK.P967
