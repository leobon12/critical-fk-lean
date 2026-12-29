import CriticalFK.P468Subtree

/-! Terminal cells either are even-level disks or lie strictly inside odd-level disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

theorem standard_ancestor {ν : Nd} {t : Ty} (hν : cutState ν = .standard t) :
    ∃ s σ k l, σ ≠ [] ∧ ν = l ++ (s, k) :: beadAddress s σ := by
  induction ν generalizing t with
  | nil => simp [cutState] at hν
  | cons i ν ih =>
      cases hv : cutState ν with
      | root => simp [cutState, hv, PrefixState.next] at hν
      | bead s e =>
          by_cases hi : i.1 = s
          · obtain ⟨σ, hσ, rfl, _⟩ := beadAddress_classify hv
            refine ⟨s, σ, i.2, [], hσ, ?_⟩
            cases i
            simp_all
          · simp [cutState, hv, PrefixState.next, hi] at hν
      | standard u =>
          obtain ⟨s, σ, k, l, hσ, rfl⟩ := ih hv
          exact ⟨s, σ, k, i :: l, hσ, rfl⟩

theorem leaf_standard {ν : Nd} (hν : criticalPm.Leaf (cutState ν).ty) :
    ∃ t, cutState ν = .standard t := by
  cases hv : cutState ν with
  | standard t => exact ⟨t, rfl⟩
  | root =>
      rw [hv] at hν
      have hp := lm4_pos
      rcases hν.2 with h | h <;> change (0 : ℝ) = _ at h <;>
        dsimp [criticalPm] at h <;> linarith
  | bead s e =>
      rw [hv] at hν
      cases s <;> cases e <;> simp [PrefixState.ty, beadType, Pm.Leaf] at hν

theorem terminal_ancestor {ω : Om} {ν : Nd}
    (hν : cuttingTree.bd (cuttingInterior 0) ω ν) :
    ∃ s σ k l, σ ≠ [] ∧ ν = l ++ (s, k) :: beadAddress s σ ∧
      ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ) ∧ (Even σ.length → l = []) := by
  obtain ⟨t, ht⟩ := leaf_standard (cutting_bd_leaf hν)
  obtain ⟨s, σ, k, l, hσ, rfl⟩ := standard_ancestor ht
  refine ⟨s, σ, k, l, hσ, rfl, Tr.ex_append hν.2, fun he => ?_⟩
  by_contra hl
  exact (Tr.tl_mem hl hν.1.1) ⟨by simp, (beadAddress_even_leaf s hσ k).2 he⟩

theorem terminal_classification {ω : Om}
    (hω : ∀ κ, cutState κ = .standard ⟨.P, 0⟩ → ∀ l,
      cuttingTree.bd (cuttingInterior 0) ω (l ++ κ) →
        MapsTo ((T0 p4).ch l (subtree κ ω)) (closure half) half)
    {ν : Nd} (hν : cuttingTree.bd (cuttingInterior 0) ω ν) :
    (∃ s σ k, σ ≠ [] ∧ Even σ.length ∧ ν = (s, k) :: beadAddress s σ) ∨
    ∃ s σ k, σ ≠ [] ∧ ¬ Even σ.length ∧
      ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ) ∧
      MapsTo (cuttingTree.ch ν ω) (closure half)
        (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) := by
  obtain ⟨s, σ, k, l, hσ, rfl, hk, he⟩ := terminal_ancestor hν
  by_cases hs : Even σ.length
  · exact Or.inl ⟨s, σ, k, hσ, hs, by rw [he hs]; rfl⟩
  · refine Or.inr ⟨s, σ, k, hσ, hs, hk, ?_⟩
    have ht := odd_old_state s hσ hs k
    have hm := hω _ ht l hν
    rw [subtree_ch (standard_subtree ht)]
    exact fun z hz => mem_image_of_mem _ (hm hz)

theorem occupied_avoids_root {ω : Om} {ν : Nd} (hν : ν ≠ [])
    (ho : ω ∈ cuttingTree.ex ν) : Disjoint (cuttingTree.cs ν ω) (ω []).trace := by
  obtain ⟨l, i, rfl⟩ : ∃ l i, ν = l ++ [i] := by
    rcases List.eq_nil_or_concat ν with h | ⟨l, i, h⟩
    · exact (hν h).elim
    · exact ⟨l, i, by simpa only [List.concat_eq_append] using h⟩
  have hi := Tr.ex_append ho
  have hs : cuttingTree.S [] = std (0, 0) 0 1 := rfl
  obtain ⟨hok, _, he, _⟩ := cs_std cuttingTree_ok hs hi.2
  apply Disjoint.mono_left (cuttingTree_ok.cs_append l)
  rw [he]
  change Disjoint (id '' onSphere _) _
  rw [image_id]
  exact disjoint_left.2 fun _ hz ht => (N6_6Region.dom_in hok.1.1 hz).2 ht

theorem odd_descendant_avoids_root {ω : Om} {ν : Nd}
    (hω : ∀ κ, cutState κ = .standard ⟨.P, 0⟩ → ∀ l,
      cuttingTree.bd (cuttingInterior 0) ω (l ++ κ) →
        MapsTo ((T0 p4).ch l (subtree κ ω)) (closure half) half)
    (hν : cuttingTree.bd (cuttingInterior 0) ω ν)
    (ht : ∃ z ∈ closure half, cuttingTree.ch ν ω z ∈ (ω []).trace) :
    ∃ s σ k, σ ≠ [] ∧ Even σ.length ∧ ν = (s, k) :: beadAddress s σ := by
  rcases terminal_classification hω hν with h | ⟨s, σ, k, _, _, hk, hm⟩
  · exact h
  · obtain ⟨z, hz, ht⟩ := ht
    exact (disjoint_left.1 (occupied_avoids_root (by simp) hk) (hm hz) ht).elim

end CriticalFK.P468

#print axioms CriticalFK.P468.odd_descendant_avoids_root
