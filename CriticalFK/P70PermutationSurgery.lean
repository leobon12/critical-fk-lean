import CriticalFK.P70JoinEdge

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem perm_step {α : Type} (p : Equiv.Perm α) (x : α) : (permGraph p).Reachable x (p x) :=
  SimpleGraph.ConnectedComponent.eq.mp (component_perm_step p x).symm

theorem swap_join_step {α : Type} (G : SimpleGraph α) (a b x : α) :
    (joinEdge G a b).Reachable x (Equiv.swap a b x) := by
  by_cases hxa : x = a
  · subst x; rw [Equiv.swap_apply_left]; exact joinEdge_new G a b
  · by_cases hxb : x = b
    · subst x; rw [Equiv.swap_apply_right]; exact (joinEdge_new G a b).symm
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

theorem swap_join_reachable {α : Type} (p : Equiv.Perm α) (a b : α) {x y : α}
    (h : (joinEdge (permGraph p) a b).Reachable x y) :
    (joinEdge (permGraph (Equiv.swap a b * p)) a b).Reachable x y := by
  let q := Equiv.swap a b * p
  have hs : ∀ x, (joinEdge (permGraph q) a b).Reachable x (p x) := by
    intro x
    have ht := (joinEdge_old (permGraph q) a b (perm_step q x)).trans
      (swap_join_step (permGraph q) a b (q x))
    simpa only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_self] using ht
  apply reachable_map (joinEdge (permGraph p) a b) (joinEdge (permGraph q) a b) id _ h
  intro u v huv
  rcases huv.2 with (h | h) | (h | h)
  · rcases h.2 with h | h
    · subst v; exact hs u
    · subst u; exact (hs v).symm
  · rcases h with ⟨rfl, rfl⟩; exact joinEdge_new _ _ _
  · rcases h.2 with h | h
    · subst u; exact (hs v).symm
    · subst v; exact hs u
  · rcases h with ⟨rfl, rfl⟩; exact (joinEdge_new _ _ _).symm

theorem swap_join_iff {α : Type} (p : Equiv.Perm α) (a b x y : α) :
    (joinEdge (permGraph p) a b).Reachable x y ↔
      (joinEdge (permGraph (Equiv.swap a b * p)) a b).Reachable x y := by
  refine ⟨swap_join_reachable p a b, fun h => ?_⟩
  have ht := swap_join_reachable (Equiv.swap a b * p) a b h
  simpa only [← mul_assoc, Equiv.swap_mul_self, one_mul] using ht

theorem swap_join_card {α : Type} [Finite α] (p : Equiv.Perm α) (a b : α) :
    Nat.card (joinEdge (permGraph p) a b).ConnectedComponent =
      Nat.card (joinEdge (permGraph (Equiv.swap a b * p)) a b).ConnectedComponent := by
  apply Nat.card_congr
  exact componentEquivOfReachability (joinEdge (permGraph p) a b)
    (joinEdge (permGraph (Equiv.swap a b * p)) a b).connectedComponentMk
    (fun x y => (swap_join_iff p a b x y).trans SimpleGraph.ConnectedComponent.eq.symm)
    (fun q => by refine q.ind ?_; intro x; exact ⟨x, rfl⟩)

theorem swap_cycle_bounds {α : Type} [Finite α] (p : Equiv.Perm α) (a b : α) :
    Nat.card (permGraph p).ConnectedComponent ≤
      Nat.card (permGraph (Equiv.swap a b * p)).ConnectedComponent + 1 ∧
    Nat.card (permGraph (Equiv.swap a b * p)).ConnectedComponent ≤
      Nat.card (permGraph p).ConnectedComponent + 1 := by
  have hp := joinEdge_card_bounds (permGraph p) a b
  have hq := joinEdge_card_bounds (permGraph (Equiv.swap a b * p)) a b
  have he := swap_join_card p a b
  omega

theorem swap_joins_cycles {α : Type} [Finite α] (p : Equiv.Perm α) (a b : α)
    (hp : (permGraph p).connectedComponentMk a ≠ (permGraph p).connectedComponentMk b) :
    (permGraph (Equiv.swap a b * p)).connectedComponentMk a =
      (permGraph (Equiv.swap a b * p)).connectedComponentMk b := by
  let q := Equiv.swap a b * p
  by_contra hq
  let S : Set α := {x | (permGraph p).connectedComponentMk x = (permGraph p).connectedComponentMk a ∧
    (permGraph q).connectedComponentMk x = (permGraph q).connectedComponentMk a}
  have hmap : Set.MapsTo q S S := by
    intro x hx
    have hxq := (component_perm_step q x).trans hx.2
    refine ⟨?_, hxq⟩
    by_cases hxa : p x = a
    · have he : q x = b := by simp only [q, Equiv.Perm.mul_apply, hxa, Equiv.swap_apply_left]
      rw [he] at hxq
      exact (hq hxq.symm).elim
    · by_cases hxb : p x = b
      · have he := (component_perm_step p x).trans hx.1
        rw [hxb] at he
        exact (hp he.symm).elim
      · change (permGraph p).connectedComponentMk (Equiv.swap a b (p x)) = _
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        exact (component_perm_step p x).trans hx.1
  have hbij := (Set.toFinite S).injOn_iff_bijOn_of_mapsTo hmap |>.mp q.injective.injOn
  obtain ⟨x, hx, hxa⟩ := hbij.surjOn (show a ∈ S from ⟨rfl, rfl⟩)
  have he : p x = b := by
    have hh := congrArg (Equiv.swap a b) hxa
    simpa only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_self, Equiv.swap_apply_left] using hh
  have hh := (component_perm_step p x).trans hx.1
  rw [he] at hh
  exact hp hh.symm

theorem swap_cycle_merge {α : Type} [Finite α] (p : Equiv.Perm α) (a b : α)
    (hp : (permGraph p).connectedComponentMk a ≠ (permGraph p).connectedComponentMk b) :
    Nat.card (permGraph (Equiv.swap a b * p)).ConnectedComponent + 1 =
      Nat.card (permGraph p).ConnectedComponent := by
  have he := swap_join_card p a b
  rw [joinEdge_card_same _ a b (swap_joins_cycles p a b hp)] at he
  have hh := joinEdge_card_different (permGraph p) a b hp
  omega

#print axioms swap_cycle_merge
#print axioms swap_cycle_bounds
end CriticalFK.P70
