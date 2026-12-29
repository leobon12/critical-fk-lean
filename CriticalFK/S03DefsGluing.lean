import CriticalFK.S03DefsKernels
import CriticalFK.S03DefsTutte

/-! Explicit occurrence surgery for the central ring. A boundary dart is an
occurrence even when its vertex or its underlying edge occurs again. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.S03
open ST1

def DiskDart {p : ℕ} : Disk p → Type
  | .inl _ => Fin 0
  | .inr T => Dart T.1

def diskFlip {p : ℕ} (D : Disk p) : DiskDart D → DiskDart D :=
  match D with
  | .inl _ => Fin.elim0
  | .inr T => edgeFlip T.1

def diskNext {p : ℕ} (D : Disk p) : DiskDart D → DiskDart D :=
  match D with
  | .inl _ => Fin.elim0
  | .inr T => faceRotation (representative T.2.val).1.val

def diskCrossed {p : ℕ} (D : Disk p) : DiskDart D → Prop :=
  match D with
  | .inl _ => Fin.elim0
  | .inr T => fun a => a.1 ∈ (representative T.2.val).2

def boundaryDart {p : ℕ} (D : Disk p) (i : ℕ) : Option (DiskDart D) :=
  match D with
  | .inl _ => none
  | .inr T => some ((faceRotation (representative T.2.val).1.val)^[i] (root T.1))

abbrev RingDart {k l : ℕ} (D : Disk k) (E : Disk l) :=
  (DiskDart D ⊕ DiskDart E) ⊕ (Fin (k+l) × Bool)

def wordRank {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin (k+l) => j.val < i.val ∧ w.val j = b)).card

/-- Blue bases read forward; red bases read backward starting at its root. -/
def ringBase {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l)
    (i : Fin (k+l)) : Option (RingDart D E) :=
  if w.val i then (boundaryDart D (wordRank w i true)).map (Sum.inl ∘ Sum.inl)
  else (boundaryDart E ((l - wordRank w i false) % l)).map (Sum.inl ∘ Sum.inr)

def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val+1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def cyclicPrev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val+m-1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def ringFlip {k l : ℕ} (D : Disk k) (E : Disk l) : RingDart D E → RingDart D E
  | .inl (.inl a) => .inl (.inl (diskFlip D a))
  | .inl (.inr a) => .inl (.inr (diskFlip E a))
  | .inr (i, false) => .inr (cyclicPrev i, true)
  | .inr (i, true) => .inr (cyclicNext i, false)

/-- A triangle has cycle base/right/left on a blue base, base/left/right on red.
Fallback values are irrelevant when the ring has its specified perimeter counts. -/
def ringNext {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l)
    (a : RingDart D E) : RingDart D E :=
  match a with
  | .inr (i, b) => if b = w.val i then .inr (i, !b) else (ringBase w D E i).getD a
  | .inl a => if H : ∃ i, ringBase w D E i = some (.inl a) then
      .inr (H.choose, w.val H.choose)
    else match a with
      | .inl q => .inl (.inl (diskNext D q))
      | .inr q => .inl (.inr (diskNext E q))

def ringCrossed {k l : ℕ} (D : Disk k) (E : Disk l) : RingDart D E → Prop
  | .inl (.inl a) => diskCrossed D a
  | .inl (.inr a) => diskCrossed E a
  | .inr _ => True

/-- Exact gluing certificate, including a designated initial ring link.
The target root is not prescribed: the original FK root is counted separately. -/
def RingAssembly {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l)
    (T : ColoredSphere) (start : Dart T.1) : Prop :=
  0 < k+l ∧ ∃ e : Dart T.1 ≃ RingDart D E,
    (∀ a, e (edgeFlip T.1 a) = ringFlip D E (e a)) ∧
    (∀ a, e (faceRotation (representative T.2.val).1.val a) = ringNext w D E (e a)) ∧
    (∀ a, a.1 ∈ (representative T.2.val).2 ↔ ringCrossed D E (e a)) ∧
    ∃ i : Fin (k+l), i.val = 0 ∧ e start = .inr (i, true)

/-- Mark a traversal start in the ST1 flag interface. -/
structure MarkedLoop (n : ℕ+) where
  map : ST1.F n
  loop : Interface (representative map).1.val (representative map).2
  start : Flag n
  onLoop : (interfaceGraph (representative map).1.val (representative map).2).connectedComponentMk start = loop

/-- Matching both explicit permutation constructions defines the cut, rather
than assuming a factorization of its law. -/
def IsRingCut {n : ℕ+} (m : MarkedLoop n) {k l : ℕ}
    (w : RingWord k l) (D : Disk k) (E : Disk l) : Prop :=
  k = bluePerimeter (representative m.map) m.loop ∧
  l = redPerimeter (representative m.map) m.loop ∧
  ∃ T : ColoredSphere, ∃ e : Dart T.1 ≃ TutteSide (representative m.map),
    (∀ a, e (edgeFlip T.1 a) = tutteFlip (representative m.map) (e a)) ∧
    (∀ a, e (faceRotation (representative T.2.val).1.val a) =
      tutteNext (representative m.map) (e a)) ∧
    (∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t) ∧
    e (root T.1) = .inl (root n, false) ∧
    RingAssembly w D E T (e.symm (.inl m.start))

/-- A total cut selection. Existence/uniqueness is a statement obligation. -/
def selectedCut {n : ℕ+} (m : MarkedLoop n) (k l : ℕ) :
    Option (RingWord k l × (Disk k × Disk l)) :=
  if H : ∃ q : RingWord k l × (Disk k × Disk l), IsRingCut m q.1 q.2.1 q.2.2
  then some H.choose else none

/-- Average over the link starts with the orientation fixed by the blue side.
There is one false-bit representative for each crossed link. -/
def testedLoop {n : ℕ+} (k l : ℕ)
    (test : RingWord k l × (Disk k × Disk l) → ℝ) (M : ST1.F n) : ℝ :=
  ∑ L : Interface (representative M).1.val (representative M).2,
    (1 / (k+l : ℕ)) * ∑ t : Flag n,
      if H : (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧ t.2 = false then
        match selectedCut ⟨M, L, t, H.1⟩ k l with
        | some q => test q
        | none => 0
      else 0

example : boundaryDart pointDisk 0 = none := rfl
example {k l : ℕ} (D : Disk k) (E : Disk l) (i : Fin (k+l)) :
    ringFlip D E (.inr (i,true)) = .inr (cyclicNext i,false) := rfl
example {n : ℕ+} (m : MarkedLoop n) (k l : ℕ)
    (H : ¬∃ q : RingWord k l × (Disk k × Disk l), IsRingCut m q.1 q.2.1 q.2.2) :
    selectedCut m k l = none := by simp [selectedCut, H]
end CriticalFK.S03
