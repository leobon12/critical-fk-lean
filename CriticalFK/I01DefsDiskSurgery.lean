import CriticalFK.I01DefsReference
import CriticalFK.S19DefsTree

/-! Exact finite disk surgery. Dart permutations, crossed status, the root and
all boundary occurrences are retained. Counting statistics alone are never a
coding specification. The existence/bijection assertion is separate. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

abbrev BridgeDart {p q : ℕ} (D : S03.Disk p) (E : S03.Disk q) :=
  (S03.DiskDart D ⊕ S03.DiskDart E) ⊕ Bool

def bridgeFlip {p q} (D : S03.Disk p) (E : S03.Disk q) : BridgeDart D E → BridgeDart D E
  | .inl (.inl a) => .inl (.inl (S03.diskFlip D a))
  | .inl (.inr a) => .inl (.inr (S03.diskFlip E a))
  | .inr b => .inr (!b)

def bridgeNext {p q} (D : S03.Disk p) (E : S03.Disk q) : BridgeDart D E → BridgeDart D E
  | .inr false => (S03.boundaryDart D 0).map (Sum.inl ∘ Sum.inl) |>.getD (.inr true)
  | .inr true => (S03.boundaryDart E 0).map (Sum.inl ∘ Sum.inr) |>.getD (.inr false)
  | .inl (.inl a) => if S03.boundaryDart D (p-1) = some a then .inr true
      else .inl (.inl (S03.diskNext D a))
  | .inl (.inr a) => if S03.boundaryDart E (q-1) = some a then .inr false
      else .inl (.inr (S03.diskNext E a))

def bridgeCrossed {p q} (D : S03.Disk p) (E : S03.Disk q) : BridgeDart D E → Prop
  | .inl (.inl a) => S03.diskCrossed D a
  | .inl (.inr a) => S03.diskCrossed E a
  | .inr _ => False

/-- Generic exact isomorphism of a rooted decorated disk, including its boundary.
This is a predicate; no probability or metric conclusion is hidden in it. -/
def DiskIsomorphism {p : ℕ} (D : S03.Disk p) {α : Type}
    (flip next : α → α) (crossed : α → Prop) (root : α) : Prop :=
  ∃ e : S03.DiskDart D ≃ α,
    (∀ a, e (S03.diskFlip D a) = flip (e a)) ∧
    (∀ a, e (S03.diskNext D a) = next (e a)) ∧
    (∀ a, S03.diskCrossed D a ↔ crossed (e a)) ∧
    (S03.boundaryDart D 0).map e = some root ∧
    ∀ i < p, (S03.boundaryDart D i).map e = some (next^[i] root)

def BridgeAssembly {p q : ℕ} (D : S03.Disk p) (E : S03.Disk q)
    (T : S03.Disk (p+q+2)) : Prop :=
  DiskIsomorphism T (bridgeFlip D E) (bridgeNext D E) (bridgeCrossed D E) (.inr false)

/-- Runs start at the blue root base. Reflection changes the traversal order
while the embedded map retains its orientation. -/
def runWord (side : F14.Side) (runs : List ℕ) : List Bool :=
  ((if side = .left then runs else runs.reverse).map
    (fun r => true :: List.replicate r false)).flatten

abbrev FaceDart {p q : ℕ} (D : S03.Disk p) (E : S03.Disk q) (m : ℕ) :=
  ((S03.DiskDart D ⊕ S03.DiskDart E) ⊕ Bool) ⊕ (Fin m × Bool)

def faceBase {p q : ℕ} (D : S03.Disk p) (E : S03.Disk q)
    (word : List Bool) (i : Fin word.length) : Option (FaceDart D E word.length) :=
  let rank := ((word.take i.val).filter (fun b => b == word[i])).length
  if word[i] then if rank = 0 then some (.inl (.inr true))
    else (S03.boundaryDart E (rank-1)).map (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  else (S03.boundaryDart D ((p-rank)%p)).map (Sum.inl ∘ Sum.inl ∘ Sum.inl)

def faceFlip {p q m} (D : S03.Disk p) (E : S03.Disk q) : FaceDart D E m → FaceDart D E m
  | .inl a => .inl (bridgeFlip D E a)
  | .inr (i, false) => .inr (S03.cyclicPrev i, true)
  | .inr (i, true) => .inr (S03.cyclicNext i, false)

def faceNext {p q} (D : S03.Disk p) (E : S03.Disk q)
    (word : List Bool) : FaceDart D E word.length → FaceDart D E word.length
  | .inr (i, b) => if b = word[i] then .inr (i, !b)
      else (faceBase D E word i).getD (.inr (i,b))
  | .inl a => if h : ∃ i, faceBase D E word i = some (.inl a)
      then .inr (h.choose, word[h.choose])
      else match a with
        | .inr false =>
          (if (word.filter id).length - 1 < q then
            (S03.boundaryDart E ((word.filter id).length-1)).map
              (Sum.inl ∘ Sum.inl ∘ Sum.inr) else none).getD (.inl (.inr false))
        | .inr true => .inl (.inr true)
        | .inl (.inl d) => .inl (.inl (.inl (S03.diskNext D d)))
        | .inl (.inr d) => if S03.boundaryDart E (q-1) = some d then .inl (.inr false)
            else .inl (.inl (.inr (S03.diskNext E d)))

def faceCrossed {p q m} (D : S03.Disk p) (E : S03.Disk q) : FaceDart D E m → Prop
  | .inl a => bridgeCrossed D E a
  | .inr _ => True

def FaceAssembly {l q p : ℕ} (side : F14.Side) (runs : List ℕ)
    (D : S03.Disk l) (E : S03.Disk q) (T : S03.Disk p) : Prop :=
  0 < runs.length ∧ runs.sum = l ∧ q+2 = p+runs.length ∧
  let word := runWord side runs
  DiskIsomorphism T (faceFlip D E) (faceNext D E word)
    (faceCrossed D E) (.inl (.inr false))

/-- A rerooting keeps the entire decorated disk and its boundary order. -/
def IsReroot {p : ℕ} (D E : S03.Disk p) (i : ℕ) : Prop :=
  if p = 0 then D = E else
    ∃ r, S03.boundaryDart D i = some r ∧
      DiskIsomorphism E (S03.diskFlip D) (S03.diskNext D) (S03.diskCrossed D) r

def reroot {p : ℕ} (D : S03.Disk p) (i : ℕ) : Option (S03.Disk p) :=
  if h : ∃ E, IsReroot D E i then some h.choose else none

/-- Position of the next active slot among the boundary slots of the survivor of a
ring step, counted from its first slot in `faceNext`. The k-1 new slots N_1, ...,
N_(k-1) come first. On the left N_1 is active and the others join the h-side, on the
right N_(k-1) is active and the others join the b-side (pp. 71, 181, S08.faceSlots);
for k = 1 the next slot of that side is active. -/
def ringRoot (side : F14.Side) (k q : ℕ) : ℕ :=
  if side = .left then 0 else (k + q - 2) % q

example : ringRoot .right 1 4 = 3 := by decide
example : ringRoot .right 3 6 = 1 := by decide
example : ringRoot .left 3 6 = 0 := by decide

/-- Recursive full-incidence interpretation. The survivor is read from its active
slot, which depends on the direction of the ring; the survivor of a right bridge is
read from its last slot. Without the rerooting the drawn curve would not depend on
the coins (found by I03). -/
def Represents : F14.DiskCode → S08.Filling → Prop
  | .point, T => ∃ h : T.1 = 0, h ▸ T.2 = S03.pointDisk
  | .bridge a b, T => ∃ (D D' : S03.Disk a.perimeter) (E : S03.Disk b.perimeter),
      IsReroot D D' (if a.perimeter ≤ b.perimeter then 0 else a.perimeter - 1) ∧
      Represents a ⟨_,D'⟩ ∧ Represents b ⟨_,E⟩ ∧
      ∃ h : T.1 = a.perimeter+b.perimeter+2, BridgeAssembly D E (h ▸ T.2)
  | .ring p side runs a b, T =>
      ∃ (D : S03.Disk a.perimeter) (E E' : S03.Disk b.perimeter),
        IsReroot E E' (ringRoot side runs.length b.perimeter) ∧
        Represents a ⟨_,D⟩ ∧ Represents b ⟨_,E'⟩ ∧
        ∃ h : T.1 = p, FaceAssembly side runs D E (h ▸ T.2)

/-- Exact decoder of a raw code into the S03 owner carrier. -/
def decodedDisk (c : F14.DiskCode) : Option S08.Filling :=
  if h : ∃ D, Represents c D then some h.choose else none

/-- The independent direction tape is indexed by the fixed recursive preorder.
The future decoder theorem must identify it with physical loop occurrences. -/
def Encodes {p : ℕ} (D : S03.Disk p) (coins : ℕ → Bool) (c : F14.DiskCode) : Prop :=
  c.WellFormed ∧ Represents c ⟨p,D⟩ ∧
  ∀ i : Fin (S19.ringSides c).length,
    (S19.ringSides c)[i] = if coins i then .right else .left

def diskCode {p : ℕ} (D : S03.Disk p) (coins : ℕ → Bool) : F14.DiskCode :=
  if h : ∃ c, Encodes D coins c then h.choose else .point

end CriticalFK.I01
