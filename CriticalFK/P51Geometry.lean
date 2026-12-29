import CriticalFK.S01StatementsLocalLaws
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P51
open S01

theorem compact_union_windows {ι : Type} [Finite ι] (V : ι → Window)
    (h : ∀ i, IsCompact (closure (points (V i)))) :
    IsCompact (closure (points (⨆ i, V i))) := by
  simpa only [points, TopologicalSpace.Opens.coe_iSup, closure_iUnion_of_finite] using
    isCompact_iUnion h

theorem closure_union_windows {ι : Type} [Finite ι] (V : ι → Window) :
    closure (points (⨆ i, V i)) = ⋃ i, closure (points (V i)) := by
  simp only [points, TopologicalSpace.Opens.coe_iSup, closure_iUnion_of_finite]

theorem positiveDistance_disjoint {A B : Set ℂ} (h : positiveDistance A B) :
    Disjoint A B := by
  obtain ⟨δ, hδ, h⟩ := h
  apply disjoint_left.mpr
  intro x hx hx'
  have := h x hx x hx'
  exact hδ.not_ge (by simpa using this)

theorem separated_family {k m : ℕ} {U : Fin k → Set ℂ} {D : Fin k → Window}
    {V : Fin m → Window} (h : SeparatedPatches U D V) :
    let A : Option (Fin k) → Window := fun i => i.elim (⨆ j, V j) D
    (∀ i, IsCompact (closure (points (A i)))) ∧
    (∀ i, closure (points (A i)) ⊆ points deletedPlane) ∧
    Pairwise (fun i j => Disjoint (closure (points (A i))) (closure (points (A j)))) := by
  dsimp only
  have hDV (i : Fin k) : Disjoint (closure (points (D i)))
      (closure (points (⨆ j, V j))) := by
    rw [closure_union_windows]
    exact disjoint_iUnion_right.mpr fun j => positiveDistance_disjoint (h.2.2.2 i j)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i with
    | none => exact compact_union_windows V (fun j => (h.2.2.1 j).1)
    | some i => exact (h.1 i).2.2.1
  · intro i
    cases i with
    | none =>
      rw [Option.elim_none, closure_union_windows]
      exact iUnion_subset fun j => (h.2.2.1 j).2
    | some i => exact (h.1 i).2.2.2.1
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact (hDV j).symm
    | some i =>
      cases j with
      | none => exact hDV i
      | some j => exact h.2.1 i j (fun he => hij (congrArg some he))

/-- A finite family of disjoint compact closures admits bounded disjoint buffers. -/
theorem disjoint_buffers {ι : Type} [Fintype ι] [Nonempty ι]
    (V : ι → Window) (hc : ∀ i, IsCompact (closure (points (V i))))
    (hd : Pairwise (fun i j => Disjoint (closure (points (V i)))
      (closure (points (V j))))) :
    ∃ W : ι → Window,
      (∀ i, insideCompactly (V i) (W i)) ∧
      Bornology.IsBounded (points (⨆ i, W i)) ∧
      Pairwise (fun i j => Disjoint (points (W i)) (points (W j))) := by
  have H (p : ι × ι) : ∃ δ : ℝ, 0 < δ ∧
      (p.1 ≠ p.2 → Disjoint (thickening δ (closure (points (V p.1))))
        (thickening δ (closure (points (V p.2))))) := by
    by_cases hp : p.1 = p.2
    · exact ⟨1, by norm_num, fun hn => (hn hp).elim⟩
    · obtain ⟨δ, hδ, hh⟩ := (hd hp).exists_thickenings (hc p.1) isClosed_closure
      exact ⟨δ, hδ, fun _ => hh⟩
  choose d hd0 hdd using H
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun p _ => hd0 p
  have hδd (p : ι × ι) : δ ≤ d p := Finset.inf'_le d (Finset.mem_univ p)
  let W (i : ι) : Window := ⟨thickening δ (closure (points (V i))), isOpen_thickening⟩
  refine ⟨W, fun i => ⟨hc i, self_subset_thickening hδ _⟩, ?_, ?_⟩
  · simp only [points, TopologicalSpace.Opens.coe_iSup]
    change Bornology.IsBounded (⋃ i, thickening δ (closure (points (V i))))
    exact Bornology.isBounded_iUnion.mpr fun i => (hc i).isBounded.thickening
  · intro i j hij
    exact (hdd (i, j) hij).mono (thickening_mono (hδd (i, j)) _)
      (thickening_mono (hδd (i, j)) _)

theorem insideCompactly_union {ι : Type} [Finite ι] (V W : ι → Window)
    (h : ∀ i, insideCompactly (V i) (W i)) :
    insideCompactly (⨆ i, V i) (⨆ i, W i) := by
  refine ⟨compact_union_windows V (fun i => (h i).1), ?_⟩
  rw [closure_union_windows]
  exact iUnion_subset fun i => (h i).2.trans (le_iSup W i)

end CriticalFK.P51
