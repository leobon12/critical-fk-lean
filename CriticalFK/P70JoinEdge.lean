import CriticalFK.P70SourceIsom
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def joinEdge {α : Type} (G : SimpleGraph α) (a b : α) : SimpleGraph α :=
  relationGraph (fun x y => G.Adj x y ∨ x = a ∧ y = b)

theorem joinEdge_old {α : Type} (G : SimpleGraph α) (a b : α) {x y : α}
    (h : G.Reachable x y) : (joinEdge G a b).Reachable x y := by
  apply reachable_map G (joinEdge G a b) id _ h
  intro u v huv
  exact SimpleGraph.Adj.reachable ⟨huv.ne, Or.inl (Or.inl huv)⟩

theorem joinEdge_new {α : Type} (G : SimpleGraph α) (a b : α) :
    (joinEdge G a b).Reachable a b := by
  by_cases h : a = b
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩

def collapsePoint {α : Type} (a b x : α) : α := if x = b then a else x

theorem collapsePoint_same {α : Type} (a x : α) : collapsePoint a a x = x := by
  unfold collapsePoint
  split
  · exact ‹x = a›.symm
  · rfl

theorem collapsePoint_pair {α : Type} (a b : α) : collapsePoint a b a = collapsePoint a b b := by
  simp [collapsePoint]

theorem joinEdge_reachable {α : Type} (G : SimpleGraph α) (a b x y : α) :
    (joinEdge G a b).Reachable x y ↔
      collapsePoint (G.connectedComponentMk a) (G.connectedComponentMk b) (G.connectedComponentMk x) =
      collapsePoint (G.connectedComponentMk a) (G.connectedComponentMk b) (G.connectedComponentMk y) := by
  constructor
  · apply reachable_invariant
    intro u v huv
    rcases huv.2 with (h | h) | (h | h)
    · rw [SimpleGraph.ConnectedComponent.eq.mpr h.reachable]
    · rcases h with ⟨rfl, rfl⟩; exact collapsePoint_pair _ _
    · rw [SimpleGraph.ConnectedComponent.eq.mpr h.reachable]
    · rcases h with ⟨rfl, rfl⟩; exact (collapsePoint_pair _ _).symm
  · intro h
    by_cases hx : G.connectedComponentMk x = G.connectedComponentMk b <;>
      by_cases hy : G.connectedComponentMk y = G.connectedComponentMk b
    · exact joinEdge_old G a b (SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm))
    · simp only [collapsePoint, hx, hy, ↓reduceIte] at h
      exact ((joinEdge_old G a b (SimpleGraph.ConnectedComponent.eq.mp hx)).trans
        (joinEdge_new G a b).symm).trans
        (joinEdge_old G a b (SimpleGraph.ConnectedComponent.eq.mp h))
    · simp only [collapsePoint, hx, hy, ↓reduceIte] at h
      exact ((joinEdge_old G a b (SimpleGraph.ConnectedComponent.eq.mp h)).trans
        (joinEdge_new G a b)).trans
        (joinEdge_old G a b (SimpleGraph.ConnectedComponent.eq.mp hy.symm))
    · simp only [collapsePoint, hx, hy, ↓reduceIte] at h
      exact joinEdge_old G a b (SimpleGraph.ConnectedComponent.eq.mp h)

def componentEquivOfReachability {α β : Type} (G : SimpleGraph α) (f : α → β)
    (hf : ∀ x y, G.Reachable x y ↔ f x = f y) (hs : Function.Surjective f) :
    G.ConnectedComponent ≃ β :=
  Equiv.ofBijective (Quot.lift f (fun x y h => (hf x y).mp h)) ⟨by
    intro u v
    refine u.ind ?_
    intro x
    refine v.ind ?_
    intro y he
    exact SimpleGraph.ConnectedComponent.eq.mpr ((hf x y).mpr he), by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨G.connectedComponentMk x, rfl⟩⟩

def joinEdgeEquivSame {α : Type} (G : SimpleGraph α) (a b : α)
    (h : G.connectedComponentMk a = G.connectedComponentMk b) :
    (joinEdge G a b).ConnectedComponent ≃ G.ConnectedComponent :=
  componentEquivOfReachability (joinEdge G a b) G.connectedComponentMk
    (fun x y => by rw [joinEdge_reachable, h, collapsePoint_same, collapsePoint_same])
    (fun q => by refine q.ind ?_; intro x; exact ⟨x, rfl⟩)

def joinEdgeEquivDifferent {α : Type} (G : SimpleGraph α) (a b : α)
    (h : G.connectedComponentMk a ≠ G.connectedComponentMk b) :
    (joinEdge G a b).ConnectedComponent ≃ {q : G.ConnectedComponent // q ≠ G.connectedComponentMk b} :=
  componentEquivOfReachability (joinEdge G a b)
    (fun x => ⟨collapsePoint (G.connectedComponentMk a) (G.connectedComponentMk b)
      (G.connectedComponentMk x), by unfold collapsePoint; split <;> assumption⟩)
    (fun x y => by rw [Subtype.ext_iff]; exact joinEdge_reachable G a b x y)
    (fun q => by
      obtain ⟨x, hx⟩ : ∃ x, G.connectedComponentMk x = q.val := by
        refine q.val.ind ?_; intro x; exact ⟨x, rfl⟩
      refine ⟨x, Subtype.ext ?_⟩
      change collapsePoint _ _ _ = _
      rw [hx, collapsePoint, ite_eq_right q.property])

theorem joinEdge_card_same {α : Type} [Finite α] (G : SimpleGraph α) (a b : α)
    (h : G.connectedComponentMk a = G.connectedComponentMk b) :
    Nat.card (joinEdge G a b).ConnectedComponent = Nat.card G.ConnectedComponent :=
  Nat.card_congr (joinEdgeEquivSame G a b h)

theorem joinEdge_card_different {α : Type} [Finite α] (G : SimpleGraph α) (a b : α)
    (h : G.connectedComponentMk a ≠ G.connectedComponentMk b) :
    Nat.card (joinEdge G a b).ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  rw [Nat.card_congr (joinEdgeEquivDifferent G a b h)]
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  have he := Fintype.card_subtype_compl (fun q : G.ConnectedComponent => q = G.connectedComponentMk b)
  have heq : Fintype.card {q : G.ConnectedComponent // q = G.connectedComponentMk b} = 1 := by simp
  rw [heq] at he
  have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk b⟩
  simp only [← Nat.card_eq_fintype_card] at he hpos ⊢
  simp only [ne_eq] at ⊢
  omega

theorem joinEdge_card_bounds {α : Type} [Finite α] (G : SimpleGraph α) (a b : α) :
    Nat.card (joinEdge G a b).ConnectedComponent ≤ Nat.card G.ConnectedComponent ∧
      Nat.card G.ConnectedComponent ≤ Nat.card (joinEdge G a b).ConnectedComponent + 1 := by
  by_cases h : G.connectedComponentMk a = G.connectedComponentMk b
  · rw [joinEdge_card_same G a b h]; omega
  · have he := joinEdge_card_different G a b h; omega

#print axioms joinEdge_card_bounds
end CriticalFK.P70
