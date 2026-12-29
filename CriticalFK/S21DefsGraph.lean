import CriticalFK.S21DefsAddress
import Mathlib.Logic.Relation

/-! Full-leaf time blocks and the equality multigraph, pp.200–202.
Relations are closed before taking finite canonical representatives. In
particular loops are retained as rows but cannot join distinct components. -/
noncomputable section
open scoped BigOperators
namespace CriticalFK.S21

def Leaves.Close {n : ℕ} (F : Leaves n) (r : ℝ) (e f : Fin n) : Prop :=
  |(F.time e : ℝ) - F.time f| ≤ 8 * r
def Leaves.SameBlock {n : ℕ} (F : Leaves n) (r : ℝ) : Fin n → Fin n → Prop :=
  Relation.EqvGen (F.Close r)

/-- Canonical index of the full block, before discarding inactive blocks. -/
def Leaves.node {n : ℕ} (F : Leaves n) (r : ℝ) (e : Fin n) : Fin n := by
  classical
  let S := Finset.univ.filter (F.SameBlock r e)
  exact if h : S.Nonempty then S.min' h else e
def Leaves.nodes {n : ℕ} (F : Leaves n) (r : ℝ) (j : ℕ) : Finset (Fin n) :=
  (F.active j).image (F.node r)
def Leaves.block {n : ℕ} (F : Leaves n) (r : ℝ) (e : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun f => F.node r f = F.node r e

/-- The annulus uses every full leaf, including inactive entries. -/
def Leaves.RegularCenter {n : ℕ} (F : Leaves n) (r : ℝ) (R : ℕ)
    (j : ℕ) (e : Fin n) : Prop :=
  j ≤ F.depth e ∧ ∀ f, |(F.time f : ℝ) - F.time e| < r / (R : ℝ) ^ 4 ∨
    40 * r < |(F.time f : ℝ) - F.time e|
def Leaves.Regular {n : ℕ} (F : Leaves n) (r : ℝ) (R : ℕ)
    (j : ℕ) (v : Fin n) : Prop :=
  ∃ e, F.node r e = v ∧ F.RegularCenter r R j e
def Leaves.center {n : ℕ} (F : Leaves n) (r : ℝ) (R : ℕ)
    (j : ℕ) (v : Fin n) : Option (Fin n) := by
  classical
  let S := Finset.univ.filter fun e => F.node r e = v ∧ F.RegularCenter r R j e
  exact if h : S.Nonempty then some (S.min' h) else none
def Leaves.irregularBoxes {n : ℕ} (F : Leaves n) (s : Scales)
    (U : ℝ) (j : ℕ) : Finset ℤ := by
  classical
  exact ((F.active j).filter fun e =>
    ¬ F.Regular (s.r j) s.R j (F.node (s.r j) e)).image
      fun e => gridBox (s.r j) U (F.time e)

/-- Coordinate choices and row orientation are retained for equality smoothing.
The row says that the endpoint heights `H_source(sourceTime)` and
`H_target(targetTime)` differ by at most `width` (`H = h` or `b`; see `RowsHold`). -/
structure EqualityRow (n : ℕ) where
  source : Fin n
  target : Fin n
  sourceCoord : Fin 2
  targetCoord : Fin 2
  depth : ℕ
  width : ℝ
  erasureBin : ℕ

structure EqualityData (n m : ℕ) where
  leaves : Leaves n
  bases : Finset (Fin n)
  row : Fin m → EqualityRow n

/-- Structural validity only: a nonbase entry has its own row to a base.
No component, rank, regularity, or probability bound is built into this. -/
def EqualityData.Valid {n m : ℕ} (D : EqualityData n m) (J : ℕ) : Prop :=
  (∀ e, D.leaves.depth e ≤ J) ∧
  (∀ e ∈ D.bases, D.leaves.depth e = J) ∧
  (∀ a, (D.row a).source ∈ D.bases ∧
    (D.row a).depth = D.leaves.depth (D.row a).target) ∧
  ∀ e, e ∉ D.bases → ∃ a, (D.row a).target = e
def EqualityData.Edge {n m : ℕ} (D : EqualityData n m) (r : ℝ)
    (j : ℕ) (u v : Fin n) : Prop :=
  ∃ a, j ≤ (D.row a).depth ∧ D.leaves.node r (D.row a).source = u ∧
    D.leaves.node r (D.row a).target = v
def EqualityData.Connected {n m : ℕ} (D : EqualityData n m) (r : ℝ)
    (j : ℕ) : Fin n → Fin n → Prop := Relation.EqvGen (D.Edge r j)
def EqualityData.component {n m : ℕ} (D : EqualityData n m)
    (r : ℝ) (j : ℕ) (u : Fin n) : Fin n := by
  classical
  let S := (D.leaves.nodes r j).filter (D.Connected r j u)
  exact if h : S.Nonempty then S.min' h else u
def EqualityData.components {n m : ℕ} (D : EqualityData n m)
    (r : ℝ) (j : ℕ) : Finset (Fin n) :=
  (D.leaves.nodes r j).image (D.component r j)
def EqualityData.componentSize {n m : ℕ} (D : EqualityData n m)
    (r : ℝ) (j : ℕ) (u : Fin n) : ℕ := by
  classical
  exact ((D.leaves.nodes r j).filter fun v => D.component r j v = u).card
def EqualityData.singletons {n m : ℕ} (D : EqualityData n m)
    (r : ℝ) (j : ℕ) : Finset (Fin n) :=
  (D.components r j).filter fun v => D.componentSize r j v = 1
def EqualityData.u {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ) : ℕ :=
  (D.singletons r j).card
def EqualityData.v {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ) : ℕ :=
  (D.leaves.nodes r j).card - D.u r j
def EqualityData.c {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ) : ℕ :=
  (D.components r j).card - D.u r j
def EqualityData.imprecise {n m : ℕ} (D : EqualityData n m)
    (s : Scales) (j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun e => j ≤ (D.row e).depth ∧ s.P (j + 1) < (D.row e).width

/-- Selection depends on row order and precision, never on whether its test passes. -/
def EqualityData.selectedRow {n m : ℕ} (D : EqualityData n m)
    (s : Scales) (j : ℕ) (v : Fin n) : Option (Fin m) := by
  classical
  let S := Finset.univ.filter fun e => j ≤ (D.row e).depth ∧
    (D.row e).width ≤ s.P (j + 1) ∧
    D.leaves.node (s.r j) (D.row e).source ≠ D.leaves.node (s.r j) (D.row e).target ∧
    (D.leaves.node (s.r j) (D.row e).source = v ∨
      D.leaves.node (s.r j) (D.row e).target = v)
  exact if h : S.Nonempty then some (S.min' h) else none

def emptyEquality : EqualityData 0 0 := ⟨emptyLeaves, ∅, Fin.elim0⟩
@[simp] theorem empty_nodes (r : ℝ) (j : ℕ) : emptyLeaves.nodes r j = ∅ := by
  simp [Leaves.nodes, Leaves.active]
@[simp] theorem empty_singletons (r : ℝ) (j : ℕ) : emptyEquality.u r j = 0 := by
  simp [EqualityData.u, EqualityData.singletons, EqualityData.components, emptyEquality]

end CriticalFK.S21
