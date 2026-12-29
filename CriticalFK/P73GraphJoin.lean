import CriticalFK.P73CycleCounts

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open SimpleGraph

variable {α : Type} [Finite α]

theorem graph_invariant {β : Type*} (G : SimpleGraph α) (v : α → β)
    (hv : ∀ a b, G.Adj a b → v a = v b) {a b : α} (h : G.Reachable a b) :
    v a = v b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h w ih => exact (hv _ _ h).trans ih

theorem graph_transfer (G H : SimpleGraph α)
    (h : ∀ a b, G.Adj a b → H.Reachable a b) {a b : α} (hab : G.Reachable a b) :
    H.Reachable a b := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact .rfl
  | cons ha w ih => exact (h _ _ ha).trans ih

def componentEquiv (G H : SimpleGraph α)
    (h : ∀ a b, G.Reachable a b ↔ H.Reachable a b) :
    G.ConnectedComponent ≃ H.ConnectedComponent :=
  Equiv.ofBijective
    (Quot.lift H.connectedComponentMk (fun a b hab =>
      ConnectedComponent.eq.mpr ((h a b).mp hab))) ⟨by
      intro c d
      refine c.ind ?_
      intro a
      refine d.ind ?_
      intro b hab
      exact ConnectedComponent.eq.mpr ((h a b).mpr (ConnectedComponent.eq.mp hab)), by
      intro c
      refine c.ind ?_
      intro a
      exact ⟨G.connectedComponentMk a, rfl⟩⟩

def joinLabel (G : SimpleGraph α) (a b x : α) : G.ConnectedComponent :=
  if G.connectedComponentMk x = G.connectedComponentMk b then
    G.connectedComponentMk a else G.connectedComponentMk x

theorem joinLabel_edge (G : SimpleGraph α) (a b x y : α)
    (h : (G ⊔ edge a b).Adj x y) : joinLabel G a b x = joinLabel G a b y := by
  rcases h with h | h
  · simp only [joinLabel, ConnectedComponent.eq.mpr h.reachable]
  · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [joinLabel]

theorem join_reachable (G : SimpleGraph α) (a b : α) :
    (G ⊔ edge a b).Reachable a b := by
  by_cases h : a = b
  · subst b; exact .rfl
  · exact Adj.reachable (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩))

theorem joinLabel_eq_iff (G : SimpleGraph α) (a b x y : α) :
    joinLabel G a b x = joinLabel G a b y ↔ (G ⊔ edge a b).Reachable x y := by
  have hc : ∀ {x y}, G.connectedComponentMk x = G.connectedComponentMk y →
      (G ⊔ edge a b).Reachable x y := fun h =>
    (ConnectedComponent.eq.mp h).mono le_sup_left
  have hs := join_reachable G a b
  constructor
  · intro h
    unfold joinLabel at h
    split_ifs at h with hx hy hy
    · exact hc (hx.trans hy.symm)
    · exact (hc hx).trans (hs.symm.trans (hc h))
    · exact (hc h).trans (hs.trans (hc hy.symm))
    · exact hc h
  · exact graph_invariant _ _ (joinLabel_edge G a b)

def joinedComponentEquiv (G : SimpleGraph α) (a b : α) (hab : ¬ G.Reachable a b) :
    (G ⊔ edge a b).ConnectedComponent ≃
      {c : G.ConnectedComponent // c ≠ G.connectedComponentMk b} := by
  have hne : G.connectedComponentMk a ≠ G.connectedComponentMk b :=
    fun h => hab (ConnectedComponent.eq.mp h)
  let v : α → {c : G.ConnectedComponent // c ≠ G.connectedComponentMk b} := fun x =>
    ⟨joinLabel G a b x, by unfold joinLabel; split_ifs <;> assumption⟩
  let q : (G ⊔ edge a b).ConnectedComponent →
      {c : G.ConnectedComponent // c ≠ G.connectedComponentMk b} :=
    Quot.lift v (fun x y h => Subtype.ext ((joinLabel_eq_iff G a b x y).mpr h))
  apply Equiv.ofBijective q
  constructor
  · intro x y
    refine x.ind ?_
    intro u
    refine y.ind ?_
    intro v h
    exact ConnectedComponent.eq.mpr ((joinLabel_eq_iff G a b u v).mp (congrArg Subtype.val h))
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    refine ⟨(G ⊔ edge a b).connectedComponentMk x, Subtype.ext ?_⟩
    change G.connectedComponentMk x ≠ G.connectedComponentMk b at hc
    change joinLabel G a b x = G.connectedComponentMk x
    simp [joinLabel, hc]

theorem componentCount_join_of_not_reachable (G : SimpleGraph α) (a b : α)
    (hab : ¬ G.Reachable a b) :
    Nat.card (G ⊔ edge a b).ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  letI := Fintype.ofFinite G.ConnectedComponent
  have hc := Nat.card_congr (joinedComponentEquiv G a b hab)
  have hp : 0 < Fintype.card G.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk a⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at hc
  rw [hc, Nat.card_eq_fintype_card]
  omega

theorem componentCount_join_of_reachable (G : SimpleGraph α) (a b : α)
    (hab : G.Reachable a b) :
    Nat.card (G ⊔ edge a b).ConnectedComponent = Nat.card G.ConnectedComponent := by
  apply Nat.card_congr
  apply componentEquiv
  intro x y
  constructor
  · apply graph_transfer
    intro u v h
    rcases h with h | h
    · exact h.reachable
    · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
  · exact Reachable.mono le_sup_left

#print axioms componentCount_join_of_not_reachable
#print axioms componentCount_join_of_reachable
end CriticalFK.P73
