import CriticalFK.P73BridgeExtraction

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+}

theorem cluster_isolated (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (hf : σ a = a) (ha : a.1 ∉ A) {b : Dart n}
    (h : (clusterGraph σ A).Reachable a b) : a = b := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hab w =>
    exfalso
    rcases hab.2 with h | h
    · rcases h with h | ⟨hb, h⟩
      · exact hab.1 (hf.symm.trans h)
      · exact ha hb
    · rcases h with h | ⟨hb, h⟩
      · exact hab.1 (σ.injective (hf.trans h.symm))
      · apply ha
        rw [← h]
        exact hb

theorem edge_dart_cases (a b : Dart n) (h : b.1 = a.1) : b = a ∨ b = edgeFlip n a := by
  rcases a with ⟨i, c⟩
  rcases b with ⟨j, d⟩
  dsimp only at h
  subst j
  cases c <;> cases d <;> simp [P70.edgeFlip_apply]

theorem cluster_rotate_inv (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    (clusterGraph σ A).Reachable a (σ.symm a) := by
  have h := (cluster_rotate σ A (σ.symm a)).symm
  simpa only [apply_symm_apply] using h

theorem bridge_predecessor_retained (σ : Rotation n) (a : Dart n)
    (ha : a.1 = (root n).1)
    (hs : ¬ (clusterGraph σ (bridgeRetained n)).Reachable a (edgeFlip n a))
    (he : (componentEdges σ (bridgeRetained n) a).Nonempty) :
    (σ.symm a).1 ∈ bridgeRetained n := by
  have hna : a.1 ∉ bridgeRetained n := by simp [ha]
  have hf : σ a ≠ a := by
    intro hf
    obtain ⟨i, hi⟩ := he
    obtain ⟨hA, hreach⟩ := (mem_componentEdges σ (bridgeRetained n) a (i, false)).mp hi
    have hh := cluster_isolated σ (bridgeRetained n) a hf hna hreach
    exact hna (hh ▸ hA)
  simp only [Finset.mem_compl, Finset.mem_singleton]
  intro hh
  rcases edge_dart_cases a (σ.symm a) (hh.trans ha.symm) with hh | hh
  · apply hf
    have h := congrArg σ hh
    simpa only [apply_symm_apply] using h.symm
  · exact hs (hh ▸ cluster_rotate_inv σ (bridgeRetained n) a)

theorem boundary_inverse_deleted (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (ha : a.1 ∉ A) : (boundaryPerm σ A)⁻¹ a = σ.symm a := by
  change σ.symm ((partialFlip A).symm a) = σ.symm a
  congr 1
  apply (partialFlip A).injective
  rw [apply_symm_apply, partialFlip_apply, if_neg ha]

theorem firstEntry_one {α : Type} [Finite α] (f : Perm α) (S : Set α) (a : α)
    (h : hitsSubset f S a) (ha : a ∉ S) (hf : f a ∈ S) :
    (firstEntry f S a h).val = f a := by
  have hle : entryTime f S a h ≤ 1 := Nat.find_min' (entry_exists f S a h) hf
  have hne : entryTime f S a h ≠ 0 := by
    intro hz
    have hm := (firstEntry f S a h).property
    change f^[entryTime f S a h] a ∈ S at hm
    rw [hz] at hm
    exact ha hm
  have he : entryTime f S a h = 1 := by omega
  simp only [firstEntry, he, Function.iterate_one]

theorem bridge_boundaryEntry (σ : Rotation n) (a : Dart n)
    (ha : a.1 = (root n).1)
    (hs : ¬ (clusterGraph σ (bridgeRetained n)).Reachable a (edgeFlip n a))
    (he : (componentEdges σ (bridgeRetained n) a).Nonempty) :
    (boundaryEntry σ (bridgeRetained n) a he).val = σ.symm a := by
  have hna : a.1 ∉ bridgeRetained n := by simp [ha]
  have hp := bridge_predecessor_retained σ a ha hs he
  exact (firstEntry_one (boundaryPerm σ (bridgeRetained n))⁻¹
    {b | b.1 ∈ bridgeRetained n} a
    (nonempty_component_boundary σ (bridgeRetained n) a he) hna (by
      change ((boundaryPerm σ (bridgeRetained n))⁻¹ a).1 ∈ bridgeRetained n
      rw [boundary_inverse_deleted σ _ _ hna]
      exact hp)).trans (boundary_inverse_deleted σ _ _ hna)

#print axioms bridge_boundaryEntry
end CriticalFK.P73
