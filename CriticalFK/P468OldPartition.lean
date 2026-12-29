import CriticalFK.P468Terminal

/-! The old-side disks form a disjoint full-area family. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def beadInterior : Set Nd := {ν | ∀ t, cutState ν ≠ .standard t}

theorem bead_mem_interior (s : Side) (σ : List ℕ) : beadAddress s σ ∈ beadInterior := by
  by_cases hσ : σ = []
  · subst σ
    simp [beadInterior, beadAddress, cutState]
  · simp [beadInterior, beadAddress_state s hσ]

theorem beadInterior_tl (s : Side) (σ : List ℕ) : Tr.tl beadInterior (beadAddress s σ) := by
  induction σ with
  | nil => trivial
  | cons k σ ih => exact ⟨ih, bead_mem_interior s σ⟩

theorem old_bd {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    cuttingTree.bd beadInterior ω ((s, k) :: beadAddress s σ) := by
  refine ⟨⟨⟨beadInterior_tl s σ, bead_mem_interior s σ⟩, ?_⟩, ho⟩
  intro h
  exact h _ (beadAddress_old s hσ k)

theorem bd_old {ν : Nd} {ω : Om} (hν : cuttingTree.bd beadInterior ω ν) :
    ∃ s σ k, σ ≠ [] ∧ ν = (s, k) :: beadAddress s σ := by
  have hn : ∃ t, cutState ν = .standard t := by
    simpa only [beadInterior, mem_setOf_eq, not_forall, not_not] using hν.1.2
  obtain ⟨t, ht⟩ := hn
  obtain ⟨s, σ, k, l, hσ, rfl⟩ := standard_ancestor ht
  have hl : l = [] := by
    by_contra hl
    exact (Tr.tl_mem hl hν.1.1) _ (beadAddress_old s hσ k)
  exact ⟨s, σ, k, hσ, by rw [hl]; rfl⟩

theorem old_regions_disjoint {ω : Om} {ν μ : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) (hμ : cuttingTree.bd beadInterior ω μ)
    (hne : ν ≠ μ) : Disjoint (cuttingTree.cs ν ω) (cuttingTree.cs μ ω) := by
  rw [cuttingTree_ok.cs_eq, cuttingTree_ok.cs_eq]
  apply disjoint_left.2
  rintro z ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  have hab : b = a := OnePoint.coe_injective he
  subst b
  have h := (cuttingTree_ok.cl_props beadInterior ω).2.2.1 hne
  change Disjoint (cuttingTree.cl beadInterior ω ν) (cuttingTree.cl beadInterior ω μ) at h
  rw [Tr.cl_eq hν, Tr.cl_eq hμ] at h
  exact disjoint_left.1 h ha hb

theorem old_regions_avoid_frontier {ω : Om} {ν μ : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) (hμ : cuttingTree.bd beadInterior ω μ) :
    Disjoint (cuttingTree.cs ν ω) (frontier (cuttingTree.cs μ ω)) := by
  by_cases he : ν = μ
  · subst μ
    exact (disjoint_frontier_iff_isOpen.2 (cuttingTree_ok.cs_open ν ω)).symm
  · exact (old_regions_disjoint hν hμ he).closure_right (cuttingTree_ok.cs_open ν ω) |>.mono_right
      frontier_subset_closure

theorem terminal_in_old_regions {ω : Om} :
    cuttingTree.rg (cuttingInterior 0) ω ⊆ cuttingTree.rg beadInterior ω := by
  intro z hz
  obtain ⟨ν, hν, hz⟩ := cuttingTree_ok.mem_cl hz
  rw [Tr.cl_eq hν] at hz
  obtain ⟨s, σ, k, l, hσ, rfl, hk, -⟩ := terminal_ancestor hν
  have hin : IGBlueprint.pt z ∈ cuttingTree.cs ((s, k) :: beadAddress s σ) ω :=
    cuttingTree_ok.cs_append l (by rw [cuttingTree_ok.cs_eq]; exact ⟨z, hz, rfl⟩)
  rw [cuttingTree_ok.cs_eq] at hin
  obtain ⟨w, hw, he⟩ := hin
  obtain rfl : w = z := OnePoint.coe_injective he
  exact mem_iUnion₂.2 ⟨_, old_bd hσ hk, hw⟩

theorem ae_old_regions_full :
    ∀ᵐ ω ∂cuttingTree.P, volume (H \ cuttingTree.rg beadInterior ω) = 0 := by
  filter_upwards [cuttingTree_full 0] with ω hω
  exact measure_mono_null (sdiff_subset_sdiff_right terminal_in_old_regions) hω

end CriticalFK.P468

#print axioms CriticalFK.P468.ae_old_regions_full
#print axioms CriticalFK.P468.old_regions_avoid_frontier
