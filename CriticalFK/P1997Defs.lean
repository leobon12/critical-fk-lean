import CriticalFK.P1996Pieces
import CriticalFK.P1693Mode

/-! P1997: notions for the names of twins (`P1998.Gap10`). One surface is read as follows: the entries of the sweeps are children of the sweeps in the order of their perimeters (`Swept`); a terminal is the
caller from the time s on, with the labels which remain, and its children are the later ones in the order of their perimeters (`Stopped`). `Tidy` collects what is used about the tree; the clause
`passes` is the new one: a child takes from its parent exactly the labels which are cut off at its birth. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996

/-- A value of a tree without length, area and route. -/
def named (n : Unit ⊕ S12.PrimaryNode) : Unit ⊕ S12.PrimaryNode := n.map id nodeNames

/-- Position of a label on the boundary, 1 if it is absent. -/
def labelOf (p : S12.PrimaryNode) (j : ℕ) : ℝ := Sum.elim (fun _ => 1) id (p.2.2.2.2.2.2.2.1 j)

/-- The order of labels, as `callerNode` writes it, is read from the positions. -/
def ordered (y : ℕ → ℝ) : (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ) :=
  (fun j => .inr (y j), fun i => .inr (if y i.unpair.1 ≤ y i.unpair.2 then 0 else 1))

/-- Position of label j on the boundary of the remaining disk at time s, 1 if it is absent. -/
def seat (p : S12.PrimaryNode) (s : ℝ≥0) (j : ℕ) : ℝ :=
  match remains p s j with
  | some z => (sideOf p 0 s + z) / (sideOf p 0 s + sideOf p 1 s)
  | none => 1

/-- Mode and tree of the entry which is the caller a from the time s on (`l = (a,s,_)`). -/
def Stopped (v : SurfaceInput) (l : Spot) (m : EntryMode) (T : S12.PrimaryInput) : Prop :=
  ∃ p, nodeAt v l.1 = some p ∧
    ((l.2.1 = 0 ∧ sourceOf p ≠ 0 ∧ m = (true,signOf p,freshMode.2.2) ∧ ∀ e, named (T e) = named (treeBelow l.1 v.1 e)) ∨
    (¬ (l.2.1 = 0 ∧ sourceOf p ≠ 0) ∧ m = (false,signOf p,ordered (seat p l.2.1)) ∧
      named (T []) = .inr (Encodable.encode ([] : S12.Address),false,false,0,0,0,stepWordPath 0 [],ordered (seat p l.2.1)) ∧
      ∀ r, ∃ d, HasRank v (kidsAfter v l) d r ∧ ∀ e, named (T (r :: e)) = named (P1163.rekey (Encodable.encode (r :: e)) (treeBelow d v.1 e))))

/-- Mode and tree of the entry which is the caller of rank n among those in D (no entry if there is none). -/
def Swept (v : SurfaceInput) (D : Set S12.Address) (n : ℕ) (m : EntryMode) (T : S12.PrimaryInput) : Prop :=
  (∃ d p, HasRank v D d n ∧ nodeAt v d = some p ∧ m = modeOf p ∧ ∀ e, named (T e) = named (treeBelow d v.1 e)) ∨
  ((∀ d, ¬ HasRank v D d n) ∧ m = freshMode ∧ ∀ e, T e = .inl ())

/-- What is used about the tree of one surface. -/
structure Tidy (v : SurfaceInput) : Prop where
  form : ∀ a p, nodeAt v a = some p → p.2.2.2.2.2.2.2 = ordered (labelOf p) ∧ ∀ j, 0 ≤ labelOf p j ∧ labelOf p j ≤ 1
  born : ∀ a i c, nodeAt v (kid a i) = some c → ∃ k τ, BornAt v a i k τ
  apart : ∀ a a' i i' c c', nodeAt v (kid a i) = some c → nodeAt v (kid a' i') = some c' → perimOf c = perimOf c' → kid a i = kid a' i'
  ranked : ∀ a p, nodeAt v a = some p → ∀ r u, HasRank v (kidsAfter v (a,0,u)) (kid a r) r
  own : ∀ a p, nodeAt v a = some p → sourceOf p ≠ 0 → ∀ j, (remains p 0 j).isSome
  passes : ∀ a i k τ p c, nodeAt v a = some p → nodeAt v (kid a i) = some c → BornAt v a i k τ → sourceOf c = 0 →
    ∀ j, labelOf c j < 1 ↔ (∀ u < τ, (remains p u j).isSome) ∧ ¬ (remains p τ j).isSome

end CriticalFK.P1997
