import CriticalFK.P873Arrange
import CriticalFK.P874Cell
import CriticalFK.P656Boundary

/-! P873: which darts and which whole flags a piece takes. One set of darts serves both clauses
of `PiecesDisjoint`: a whole flag inside of the cell counts as its crossed dart. Then the exact
finite conditions on the chart of one caller (`ChartAt`), of the ring and of the two roots. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

variable {x : PalmSample}

abbrev Darts (x : PalmSample) := Set (S03.TutteSide (ST1.representative x.2.1.1.1))

/-- The flags whose whole triangle lies in the set. -/
def wholeFlags (S : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)) : Darts x :=
  Sum.inl '' {t | range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ S}

def stuff (p : MosaicPiece x) : Darts x := p.ownedDarts ∪ wholeFlags p.cell

theorem stuff_ren (σ κ : ℕ → ℕ) (p : MosaicPiece x) : stuff (renPiece σ κ p) = stuff p := by
  rw [stuff, stuff, ownedDarts_ren, cell_ren]

theorem apart_of_stuff {p q : MosaicPiece x} (h : Disjoint (stuff p) (stuff q)) :
    Disjoint p.ownedDarts q.ownedDarts ∧ p.Apart q :=
  ⟨h.mono subset_union_left subset_union_left, fun t ht =>
    disjoint_left.mp h (Or.inr ⟨t, ht.1, rfl⟩) (Or.inr ⟨t, ht.2, rfl⟩)⟩

/-- Darts and cell of the caller with the chronological name `n`. -/
def nameDarts (x : PalmSample) (n : S12.Address) : Darts x :=
  ((mosaicCaller x n).map fun c => range c.disk.dart).getD ∅

def nameCell (x : PalmSample) (n : S12.Address) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ((mosaicCaller x n).map fun c => c.disk.cell).getD ∅

/-- The caller exists and its disk has a boundary. -/
def Live (x : PalmSample) (n : S12.Address) : Prop :=
  ∃ c, mosaicCaller x n = some c ∧ 0 < c.disk.filling.1

/-- Some boundary side of the caller `n` is no side of the set `S`. -/
def Misses (x : PalmSample) (n : S12.Address) (S : Darts x) : Prop :=
  ∃ c, mosaicCaller x n = some c ∧ ∃ m ∈ c.disk.boundary, ∀ e ∈ S, sideNumber e ≠ m

/-- The name of a child; the label 0 at the root is kept for the red caller. -/
def child (a : S12.Address) (r : ℕ) : S12.Address := if a = [] then [r + 1] else a ++ [r]

/-- The raw pieces of one block on its own. -/
def Block.piece (b : Block) (x : PalmSample) (P : ℝ) (u : Seeds) (i : ℕ) (r : MosaicRequest) :
    MosaicPiece x := readMosaicPiece x P b.q (u, b.l) i r

def Block.region (b : Block) (x : PalmSample) (P : ℝ) (u : Seeds) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  {z | ∃ i r, b.q[i]? = some r ∧ z ∈ (b.piece x P u i r).cell}

/-- The finite conditions on one block alone. -/
structure Block.Good (b : Block) (x : PalmSample) (P : ℝ) (u : Seeds) : Prop where
  valid : ∀ i r, b.q[i]? = some r → (b.piece x P u i r).Valid P b.q (u, b.l)
  separate : ∀ i r j s, b.q[i]? = some r → b.q[j]? = some s → i ≠ j →
    (b.piece x P u i r).Separate (b.piece x P u j s)
  apart : ∀ i r j s, b.q[i]? = some r → b.q[j]? = some s → i ≠ j →
    Disjoint (stuff (b.piece x P u i r)) (stuff (b.piece x P u j s))
  alive : ∀ i a t, b.q[i]? = some (.terminal a t) →
    ∃ z, (b.piece x P u i (.terminal a t)).after = some z ∧ 0 < z.disk.filling.1

def IsCentral (r : MosaicRequest) : Prop := ∃ t u, r = .central t u

/-- Syntax of a block: ranks fit, and there is no fresh request. -/
def Block.Shape (b : Block) : Prop :=
  b.l.length = b.q.length ∧
  (∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r → r.isJump = false → b.l[i]? = some 0) ∧
  ∀ r ∈ b.q, ∀ a, r ≠ .fresh a

/-- The neutral marks of a block: one key cuts one axis at one place (the seeds in this clause are
not read), and every key belongs to the number `c`. Blocks with different numbers share no key. -/
def Block.Marks (b : Block) (c : ℕ) : Prop :=
  MarksSeparate b.q (fun _ => 0, b.l) ∧ ∀ r ∈ b.q, ∀ (lo hi : ℚ) (k : ℕ),
    MosaicTime.mark lo hi k ∈ r.times → k.unpair.1 = c

/-- The number of the caller `n`; the central ring has the number 0. -/
def ownKey (n : S12.Address) : ℕ := Encodable.encode n + 1

theorem ownKey_injective : Function.Injective ownKey := fun _ _ h =>
  Encodable.encode_injective (Nat.succ_injective h)

/-- The marks of a renamed request. -/
theorem mark_ren {σ κ : ℕ → ℕ} {r : MosaicRequest} {lo hi : ℚ} {k : ℕ}
    (h : MosaicTime.mark lo hi k ∈ (renReq σ κ r).times) :
    ∃ k', k = κ k' ∧ MosaicTime.mark lo hi k' ∈ r.times := by
  have key : ∀ t : MosaicTime, MosaicTime.mark lo hi k = renTime σ κ t →
      ∃ k', k = κ k' ∧ MosaicTime.mark lo hi k' = t := by
    intro t ht
    cases t <;> simp only [renTime, reduceCtorEq, MosaicTime.mark.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨_, rfl, rfl⟩
  cases r <;> simp only [renReq, MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;>
    first
      | exact h.elim
      | (rcases h with h | h
         · obtain ⟨k', h1, h2⟩ := key _ h; exact ⟨k', h1, Or.inl h2⟩
         · obtain ⟨k', h1, h2⟩ := key _ h; exact ⟨k', h1, Or.inr h2⟩)
      | exact key _ h

@[simp] theorem markAxis_ren (σ κ : ℕ → ℕ) (ρ : ℕ) (r : MosaicRequest) :
    markAxis ρ (renReq σ κ r) = markAxis ρ r := by cases r <;> rfl

/-- All requests of the block speak about the caller `n`. -/
def Block.Named (b : Block) (n : S12.Address) : Prop :=
  b.Shape ∧ ∀ r ∈ b.q, r.address = n ∧ ¬ IsCentral r

/-- The block `b` is a chart of the caller `n` with the children `K` left out: good pieces inside
of its disk, apart from the children, which cover the cell together with the children. -/
structure ChartAt (x : PalmSample) (P : ℝ) (u : Seeds) (n : S12.Address) (b : Block)
    (K : Finset ℕ) : Prop where
  live : Live x n
  good : b.Good x P u
  inside : ∀ i r, b.q[i]? = some r → stuff (b.piece x P u i r) ⊆ nameDarts x n
  cover : nameCell x n ⊆ b.region x P u ∪ ⋃ s ∈ K, nameCell x (child n s)
  kids : ∀ s ∈ K, Live x (child n s) ∧ nameDarts x (child n s) ⊆ nameDarts x n ∧
    Misses x n (nameDarts x (child n s)) ∧
    ∀ i r, b.q[i]? = some r → Disjoint (stuff (b.piece x P u i r)) (nameDarts x (child n s))
  kids_apart : ∀ s ∈ K, ∀ s' ∈ K, s ≠ s' →
    Disjoint (nameDarts x (child n s)) (nameDarts x (child n s'))

/-- The whole flags of the central ring. -/
def ringStuff (x : PalmSample) : Darts x := wholeFlags ((centralPanel x).slice 0 (palmBlue x))

/-- The block `b` cuts the central ring. -/
structure RingAt (x : PalmSample) (P : ℝ) (u : Seeds) (b : Block) : Prop where
  good : b.Good x P u
  inside : ∀ i r, b.q[i]? = some r → stuff (b.piece x P u i r) ⊆ ringStuff x
  cover : (centralPanel x).slice 0 (palmBlue x) ⊆ b.region x P u

/-- The two root disks and the central ring cover the sphere and have nothing in common. -/
structure RootExact (x : PalmSample) : Prop where
  blue : Live x []
  red : Live x [0]
  apart : Disjoint (nameDarts x []) (nameDarts x [0])
  ring : Disjoint (ringStuff x) (nameDarts x []) ∧ Disjoint (ringStuff x) (nameDarts x [0])
  cover : nameCell x [] ∪ nameCell x [0] ∪ (centralPanel x).slice 0 (palmBlue x) = univ

/-- Different physical disks. -/
def KeyNe (x : PalmSample) (n n' : S12.Address) : Prop :=
  ∀ c d, mosaicCaller x n = some c → mosaicCaller x n' = some d → c.disk.key ≠ d.disk.key

theorem KeyNe.symm {n n' : S12.Address} (h : KeyNe x n n') : KeyNe x n' n :=
  fun c d hc hd he => h d c hd hc he.symm

theorem boundary_perm {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (h : D.key = E.key)
    (m : ℕ) : m ∈ D.boundary ↔ m ∈ E.boundary := by
  simp only [EmbeddedDisk.key, List.cons.injEq] at h
  rw [← List.mem_mergeSort (le := fun a b => decide (a ≤ b)), h.2.2, List.mem_mergeSort]

theorem boundary_dart {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {m : ℕ}
    (h : m ∈ D.boundary) : ∃ e ∈ range D.dart, sideNumber e = m := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨_, ⟨a, rfl⟩, ha⟩

theorem keyNe_of_misses {n n' : S12.Address} {S : Darts x} (h : Misses x n S)
    (hS : nameDarts x n' ⊆ S) : KeyNe x n n' := by
  intro c d hc hd he
  obtain ⟨c', hc', m, hm, hS'⟩ := h
  cases hc.symm.trans hc'
  obtain ⟨e, hed, rfl⟩ := boundary_dart ((boundary_perm he m).mp hm)
  exact hS' e (hS (by simpa [nameDarts, hd] using hed)) rfl

theorem keyNe_of_disjoint {n n' : S12.Address} (hl : Live x n)
    (h : Disjoint (nameDarts x n) (nameDarts x n')) : KeyNe x n n' := by
  intro c d hc hd he
  obtain ⟨c', hc', hp⟩ := hl
  cases hc.symm.trans hc'
  obtain ⟨m, hm⟩ : ∃ m, m ∈ c.disk.boundary :=
    List.exists_mem_of_length_pos (by rw [P656.boundary_length]; exact hp)
  obtain ⟨e, he1, h1⟩ := boundary_dart hm
  obtain ⟨e', he2, h2⟩ := boundary_dart ((boundary_perm he m).mp hm)
  obtain rfl := P656.sideNumber_injective (h1.trans h2.symm)
  exact disjoint_left.mp h (by simpa [nameDarts, hc] using he1) (by simpa [nameDarts, hd] using he2)

end CriticalFK.P873
