import CriticalFK.P73MissedCycles

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

variable {n : ℕ+}

def submapComponentLabel (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    Option (missedCycles σ (retainedDarts A)) :=
  if h : hitsSubset σ (retainedDarts A) a then none else
    some ⟨cycleClass σ a, fun hc => h ((hitsSubset_class σ _ a).mpr hc)⟩

theorem submapComponentLabel_cycle (σ : Rotation n) (A : Finset (Edge n)) {a b : Dart n}
    (hab : σ.SameCycle a b) : submapComponentLabel σ A a = submapComponentLabel σ A b := by
  have hhit := hitsSubset_cycle σ (retainedDarts A) hab
  have hclass := (cycleClass_eq_iff σ _ _).mpr hab
  unfold submapComponentLabel
  split_ifs with ha hb hb
  · rfl
  · exact (hb (hhit.mp ha)).elim
  · exact (ha (hhit.mpr hb)).elim
  · exact congrArg some (Subtype.ext hclass)

theorem submapComponentLabel_flip (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (ha : a.1 ∈ A) : submapComponentLabel σ A a = submapComponentLabel σ A (edgeFlip n a) := by
  have hx := hitsSubset_mem σ (retainedDarts A) ⟨a, ha⟩
  have hy := hitsSubset_mem σ (retainedDarts A) (submapFlip A ⟨a, ha⟩)
  simp only [submapFlip_apply] at hy
  simp [submapComponentLabel, hx, hy]

theorem submapComponentLabel_eq_iff (σ : Rotation n) (A : Finset (Edge n))
    (hc : ∀ a b, (submapGraph σ A).Reachable a b) (a b : Dart n) :
    submapComponentLabel σ A a = submapComponentLabel σ A b ↔
      (clusterGraph σ A).Reachable a b := by
  constructor
  · intro h
    unfold submapComponentLabel at h
    split_ifs at h with ha hb hb
    · obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact (vertex_cluster_reachable σ A hx).trans
        ((submap_reachable_forward σ A (hc x y)).trans (vertex_cluster_reachable σ A hy).symm)
    · exact vertex_cluster_reachable σ A
        ((cycleClass_eq_iff σ _ _).mp (congrArg Subtype.val (Option.some.inj h)))
  · apply graph_invariant
    intro x y hxy
    rcases hxy.2 with (hxy | ⟨hm, hxy⟩) | (hxy | ⟨hm, hxy⟩)
    · subst y; exact submapComponentLabel_cycle σ A (Perm.SameCycle.apply_right .rfl)
    · subst y; exact submapComponentLabel_flip σ A x hm
    · subst x; exact submapComponentLabel_cycle σ A (Perm.SameCycle.apply_left .rfl)
    · subst x; exact (submapComponentLabel_flip σ A y hm).symm

theorem submapComponentLabel_surjective (σ : Rotation n) (A : Finset (Edge n))
    (a : retainedDarts A) : Function.Surjective (submapComponentLabel σ A) := by
  intro z
  cases z with
  | none =>
    refine ⟨a.val, ?_⟩
    simp [submapComponentLabel, hitsSubset_mem σ _ a]
  | some c =>
    obtain ⟨x, hx⟩ := Quot.exists_rep c.val
    have hcx : cycleClass σ x = c.val := hx
    have hn : ¬ hitsSubset σ (retainedDarts A) x := by
      intro h
      exact c.property (hcx ▸ (hitsSubset_class σ _ x).mp h)
    refine ⟨x, ?_⟩
    simp only [submapComponentLabel, hn, ↓reduceDIte]
    exact congrArg some (Subtype.ext hcx)

def submapComponentEquiv (σ : Rotation n) (A : Finset (Edge n)) (a : retainedDarts A)
    (hc : ∀ x y, (submapGraph σ A).Reachable x y) :
    (clusterGraph σ A).ConnectedComponent ≃ Option (missedCycles σ (retainedDarts A)) :=
  componentLabelEquiv _ _ (submapComponentLabel_surjective σ A a)
    (fun x y => (submapComponentLabel_eq_iff σ A hc x y).symm)

theorem submap_component_count (σ : Rotation n) (A : Finset (Edge n)) (a : retainedDarts A)
    (hc : ∀ x y, (submapGraph σ A).Reachable x y) :
    k σ A = Nat.card (missedCycles σ (retainedDarts A)) + 1 := by
  rw [k_eq_nat_card, Nat.card_congr (submapComponentEquiv σ A a hc), Finite.card_option]

theorem submap_euler (M : PlanarMap n) (A : Finset (Edge n)) (a : retainedDarts A)
    (hc : ∀ x y, (submapGraph M.val A).Reachable x y) :
    cycleCount (submapRotation M.val A) + cycleCount (submapBoundary M.val A) = A.card + 2 := by
  have hr := ribbonEuler M A
  have hk := submap_component_count M.val A a hc
  have hv := cycleCount_return_missed M.val (retainedDarts A)
  rw [cycleCount_rotation] at hv
  change cycleCount (submapRotation M.val A) +
    Nat.card (missedCycles M.val (retainedDarts A)) = vertexCount M.val at hv
  have hg : ∀ x : Dart n, partialFlip A x ∈ retainedDarts A ↔ x ∈ retainedDarts A := by
    intro x
    by_cases hx : x.1 ∈ A <;> simp [partialFlip_apply, retainedDarts, hx, P70.edgeFlip_apply]
  have hfix : ∀ x : Dart n, x ∉ retainedDarts A → partialFlip A x = x :=
    fun _ hx => if_neg hx
  have hb := return_count_balance M.val (partialFlip A) (retainedDarts A) hg hfix
  change cycleCount (returnPerm (boundaryPerm M.val A) (retainedDarts A)) + cycleCount M.val =
    cycleCount (submapRotation M.val A) + cycleCount (boundaryPerm M.val A) at hb
  rw [← submap_boundary_return, cycleCount_inv, cycleCount_rotation] at hb
  omega

#print axioms submap_euler
end CriticalFK.P73
