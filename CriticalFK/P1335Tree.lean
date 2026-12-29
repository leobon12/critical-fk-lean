import CriticalFK.P1335Defs

/-! P1335: the tree of the loops of the finite sphere, seen from the marked loop. Vertices of the triangulation are orbits of
`tutteNext ∘ tutteFlip`; a loop separates two vertices if every path along edges crosses it. All data are read off the loops: every
triangle belongs to exactly one loop, so the volume behind a loop is a sum of perimeters. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- Around a vertex, or across an edge which the loop `L` does not cross. -/
def sideGraph (x : PalmSample) (L : Loop x) : SimpleGraph (S03.TutteSide (P1177.sphere x)) :=
  ST1.relationGraph fun a b => S03.tutteNext _ (S03.tutteFlip _ a) = b ∨
    (S03.tutteFlip _ a = b ∧ ∀ t, a = .inl t → (ST1.interfaceGraph (P1177.sphere x).1.val (P1177.sphere x).2).connectedComponentMk t ≠ L)

/-- The loop of a flag. -/
def loopAt (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) : Loop x :=
  (ST1.interfaceGraph (P1177.sphere x).1.val (P1177.sphere x).2).connectedComponentMk t

/-- `L` separates `L'` from the marked loop: `L` is a proper ancestor of `L'`. -/
def Sep (x : PalmSample) (L L' : Loop x) : Prop :=
  L ≠ L' ∧ L ≠ center x ∧ ∀ t, loopAt x t = L' → ¬ (sideGraph x L).Reachable (.inl t) (.inl x.2.2)

/-- Number of proper ancestors; the marked loop is not counted. -/
def depth (x : PalmSample) (L : Loop x) : ℕ := (Finset.univ.filter fun A => Sep x A L).card

/-- Number of triangles of a loop. -/
def size (x : PalmSample) (L : Loop x) : ℕ := blue x L + red x L

/-- Number of triangles strictly behind a loop. -/
def vol (x : PalmSample) (L : Loop x) : ℕ := ∑ L' ∈ Finset.univ.filter (fun L' => Sep x L L'), size x L'

/-- The marked loop lies on the blue side (flags with bit `false` start at a blue vertex). -/
def NearBlue (x : PalmSample) (L : Loop x) : Prop :=
  ∃ t, loopAt x t = L ∧ t.2 = false ∧ (sideGraph x L).Reachable (.inl t) (.inl x.2.2)

/-- Perimeter on the side of the marked loop, and behind the loop. -/
def near (x : PalmSample) (L : Loop x) : ℕ := if NearBlue x L then blue x L else red x L
def far (x : PalmSample) (L : Loop x) : ℕ := if NearBlue x L then red x L else blue x L

/-- One loop in front of `L`: perimeters, depth, and the volume behind it unless `L` itself is behind it. -/
abbrev Entry := (ℕ × ℕ) × ℕ × Option ℕ

/-- What is read in front of a loop: color and perimeter of the near side, the perimeters of the marked loop, all loops in front. -/
abbrev Reading := (Bool × ℕ) × (ℕ × ℕ) × Multiset Entry

def entry (x : PalmSample) (L L' : Loop x) : Entry :=
  ((blue x L', red x L'), depth x L', if Sep x L' L then none else some (vol x L'))

def front (x : PalmSample) (L : Loop x) : Finset (Loop x) := Finset.univ.filter fun L' => L' ≠ L ∧ ¬ Sep x L L'

def nearRead (x : PalmSample) (L : Loop x) : Reading :=
  ((decide (NearBlue x L), near x L), (blue x (center x), red x (center x)), (front x L).val.map (entry x L))

/-- A disk with a marked dart; the bit is `true` if the disk is the blue side of the ring. -/
abbrev Code := Bool × Σ k : ℕ, Σ D : S03.Disk k, S03.DiskDart D

/-- The sphere is cut along `L`, read from its flag `s`; `c` is the side of the marked loop with the mark, and the other disk has
perimeter `l` and volume `v`. -/
def Cut (x : PalmSample) (L : Loop x) (s : ST1.Flag (ST4.size x.1)) (c : Code) (l v : ℕ) : Prop :=
  ∃ h : loopAt x s = L, s.2 = false ∧ ∃ E : S03.Disk l, S03.diskVolume E = v ∧
    ((c.1 = true ∧ ∃ (w : S03.RingWord c.2.1 l) (e : S03.TutteSide (P1177.sphere x) ≃ S03.RingDart c.2.2.1 E),
        RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w c.2.2.1 E e ∧ e (.inl x.2.2) = .inl (.inl c.2.2.2)) ∨
     (c.1 = false ∧ ∃ (w : S03.RingWord l c.2.1) (e : S03.TutteSide (P1177.sphere x) ≃ S03.RingDart E c.2.2.1),
        RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w E c.2.2.1 e ∧ e (.inl x.2.2) = .inl (.inr c.2.2.2)))

/-- Weight of the perimeter behind a ring, given the perimeter `k` in front. -/
def ringWeight (k l : ℕ) : ℝ≥0∞ := ENNReal.ofReal (S03.ringKernel k l * S03.f l / (k + l : ℕ))

/-- The unit of volume. -/
def unit (P : ℝ) : ℝ := P ^ 2 / Real.log P ^ 2

/-- The weight of the event that the volume behind lies in `V`. -/
def farMass (k l : ℕ) (V : Set ℤ) : ℝ≥0∞ := ringWeight k l * S03.volumeLaw l V

/-- A loop of size of order `P`, not too deep. -/
def Big (δ P : ℝ) (h : ℕ) (x : PalmSample) (L : Loop x) : Prop :=
  L ≠ center x ∧ (δ * P ≤ blue x L ∧ (blue x L : ℝ) ≤ P / δ) ∧ (δ * P ≤ red x L ∧ (red x L : ℝ) ≤ P / δ) ∧ depth x L ≤ h

end CriticalFK.P1335
