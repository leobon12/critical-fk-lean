import CriticalFK.S11DefsPortions
import CriticalFK.S10DefsWalls
import Mathlib.Data.ENat.Lattice

/-! Local wall routes and shields (pp. 99–101). S10 owns the wall system.
Local distance counts changes of full-wall vertex along actual connected arcs;
it never identifies disconnected pieces merely because of a remote completion. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.S11

abbrev WallPoint := ℕ × Sph

structure WallArc where
  vertex : ℕ
  arc : DirectedPortion

def wallTrace (S : S10.WallSystem) (i : ℕ) : Set Sph :=
  match S i with | none => ∅ | some W => W.loop.trace

def WallArc.In (S : S10.WallSystem) (U : Set Sph) (a : WallArc) : Prop :=
  a.arc.trace ⊆ wallTrace S a.vertex ∧ a.arc.trace ⊆ U

/-- Consecutive segments share their actual endpoint. Pauses cost nothing. -/
def ArcChain : List WallArc → Prop
  | [] => True
  | [_] => True
  | a :: b :: r => a.arc.finish = b.arc.start ∧ ArcChain (b :: r)

def routeCost : List WallArc → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: r => (if a.vertex = b.vertex then 0 else 1) + routeCost (b :: r)

def IsLocalRoute (S : S10.WallSystem) (U : Set Sph)
    (x y : WallPoint) (r : List WallArc) : Prop :=
  (r = [] ∧ x = y ∧ x.2 ∈ U ∩ wallTrace S x.1) ∨
  (∃ a b, r.head? = some a ∧ r.getLast? = some b ∧
    a.vertex = x.1 ∧ b.vertex = y.1 ∧ a.arc.start = x.2 ∧ b.arc.finish = y.2 ∧
    (∀ c ∈ r, c.In S U) ∧ ArcChain r)

/-- Infinity for no route, zero for the empty route at a valid occurrence. -/
def localWallDistance (S : S10.WallSystem) (U : Set Sph) (x y : WallPoint) : ℕ∞ :=
  ⨅ r : {r : List WallArc // IsLocalRoute S U x y r}, (routeCost r.val : ℕ∞)

/-- A finite nonempty shield, with each actual arc and its full-wall vertex.
An on-wall arch also records the distinguished wall among these entries. -/
structure Shield where
  size : ℕ
  arcs : Fin (size + 1) → WallArc
  basepoint : Fin (size + 1) → Sph
  comparison : Set Sph
  inside : Set Sph
  distinguished : Option ℕ

def Shield.Valid (S : S10.WallSystem) (H : Shield) : Prop :=
  H.inside ⊆ H.comparison ∧
  ∀ i, (H.arcs i).In S H.comparison ∧
    H.basepoint i ∈ (H.arcs i).arc.trace

def shieldDistance (S : S10.WallSystem) (H : Shield)
    (i : Fin (H.size + 1)) (w : WallPoint) : ℕ∞ :=
  ⨅ z : {z : Sph // z ∈ (H.arcs i).arc.trace},
    localWallDistance S H.comparison ((H.arcs i).vertex, z.val) w

def shieldMinimum (S : S10.WallSystem) (depth : ℕ → ℕ∞)
    (H : Shield) (w : WallPoint) : ℕ∞ :=
  ⨅ i : Fin (H.size + 1), depth (H.arcs i).vertex + shieldDistance S H i w

/-- Same-wall last-entry is a CONCLUSION to prove, not an axiom of `Shield`.
This predicate states the exact graph inequality that the separator must give. -/
def SameWallInterception (S : S10.WallSystem) (depth : ℕ → ℕ∞) (H : Shield) : Prop :=
  ∀ w : WallPoint, w.2 ∈ H.inside ∩ wallTrace S w.1 →
    ∃ i, depth (H.arcs i).vertex + shieldDistance S H i w ≤ depth w.1

def DepthFormula (S : S10.WallSystem) (depth : ℕ → ℕ∞) (H : Shield) : Prop :=
  ∀ w : WallPoint, w.2 ∈ H.inside ∩ wallTrace S w.1 →
    depth w.1 = shieldMinimum S depth H w ∧ shieldMinimum S depth H w < ⊤

/-- Equality modulo a common EVEN shift, separately on every side chart. -/
def EvenTranslate {ι : Type*} (a b : ι → ℤ) : Prop :=
  ∃ k : ℤ, ∀ i, a i = b i + 2 * k

example : routeCost [] = 0 := rfl
example (a : WallArc) : routeCost [a] = 0 := rfl
example (a b : WallArc) (h : a.vertex = b.vertex) : routeCost [a, b] = 0 := by
  simp [routeCost, h]
example {ι : Type*} (a : ι → ℤ) : EvenTranslate a a :=
  ⟨0, fun _ => by simp⟩
theorem localWallDistance_self (S : S10.WallSystem) (U : Set Sph)
    (x : WallPoint) (hx : x.2 ∈ U ∩ wallTrace S x.1) :
    localWallDistance S U x x = 0 := by
  apply le_antisymm _ zero_le
  exact (iInf_le _ ⟨[], Or.inl ⟨rfl, rfl, hx⟩⟩).trans (by simp [routeCost])

end CriticalFK.S11
