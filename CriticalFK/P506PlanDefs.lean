import CriticalFK.P506Selectors
import CriticalFK.P506Repair
import CriticalFK.I01StatementsSegments
import CriticalFK.F14DiskProofs

/-! Local finite interfaces for the remaining chronological realization proof.
These predicates describe incidences and finite drawings, with no probability,
estimate, limiting property, or selector-success test in any object definition. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P506
open I01

/-- A disk embedded in the original Tutte sphere. Boundary face successors
need not be ambient face successors; their vertex turns still agree. -/
structure DiskGeometry {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M) : Prop where
  injective : Function.Injective T.dart
  flip : ∀ a, T.dart (S03.diskFlip T.filling.2 a) = S03.tutteFlip M (T.dart a)
  next : ∀ a, (∀ i < T.filling.1, S03.boundaryDart T.filling.2 i ≠ some a) →
    T.dart (S03.diskNext T.filling.2 a) = S03.tutteNext M (T.dart a)
  crossed : ∀ a, S03.diskCrossed T.filling.2 a ↔ ∃ t, T.dart a = .inl t
  turn : ∀ a, sideOrigin M (T.dart (S03.diskNext T.filling.2
    (S03.diskFlip T.filling.2 a))) = sideOrigin M (T.dart a)
  colour : ∀ i a, S03.boundaryDart T.filling.2 i = some a →
    ∃ q, T.dart a = .inr q ∧ (S03.triangleFlag M q).2 = !T.blue

def InitialGeometry : Prop :=
  ∀ (red : Bool) p (D : S03.Disk p) (J : JoinedDisk p D),
    Coloured.ExactAt red J → DiskGeometry (Coloured.interiorAt red J)

def BridgeSplitting : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (a b : F14.DiskCode) (T : EmbeddedDisk M),
    (F14.DiskCode.bridge a b).WellFormed → Represents (.bridge a b) T.filling →
    DiskGeometry T → ∃ D E, IsEmbeddedSplit (.bridge a b) T D E

def RingSplitting : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (p : ℕ) (s : F14.Side) (runs : List ℕ)
    (a b : F14.DiskCode) (T : EmbeddedDisk M),
    (F14.DiskCode.ring p s runs a b).WellFormed →
    Represents (.ring p s runs a b) T.filling → DiskGeometry T →
    ∃ D E, IsEmbeddedSplit (.ring p s runs a b) T D E

def SplitInheritance : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (c : F14.DiskCode) (T D E : EmbeddedDisk M),
    c.WellFormed → DiskGeometry T → IsEmbeddedSplit c T D E →
    DiskGeometry D ∧ DiskGeometry E ∧ D.cell ⊆ T.cell ∧ E.cell ⊆ T.cell

def BridgeDrawing : Prop :=
  ∀ p (D : S03.Disk p) (J : JoinedDisk p D) (a b : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1)),
    (F14.DiskCode.bridge a b).WellFormed → DiskGeometry T → DiskGeometry U →
    retainedEmbedding (.bridge a b) T = some U →
    ∃ w, DrawsAdvance J (.bridge a b) T U w

def RingDrawing : Prop :=
  ∀ p (D : S03.Disk p) (J : JoinedDisk p D) (q : ℕ) (s : F14.Side)
    (runs : List ℕ) (a b : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1)),
    (F14.DiskCode.ring q s runs a b).WellFormed → DiskGeometry T → DiskGeometry U →
    retainedEmbedding (.ring q s runs a b) T = some U →
    ∃ w, DrawsAdvance J (.ring q s runs a b) T U w

/-- Equal unit-time pieces, clamped at the two terminal times. -/
def clampedChain {X : Type*} (k : ℕ) (f : ℕ → ℝ → X) (t : ℝ) : X :=
  let u := max 0 (min (k : ℝ) t)
  let i := min ⌊u⌋₊ (k-1)
  f i (u-i)

/-- Gluing finite valid flag paths, first within each code and then between
successive codes. This statement concerns arbitrary finite polygonal data. -/
def FinitePolygonalGluing : Prop :=
  ∀ n (s : ST1.Sample (ST4.size n)) (k : ℕ) (base : ℕ → ST1.Sphere)
    (codes : ℕ → PolygonalCode) (S : Set ST1.Sphere),
    0 < k →
    (∀ i < k, (codes i).Valid s ∧
      polygonalPoint s (base i) (codes i) 0 = base i ∧
      polygonalPoint s (base i) (codes i) 1 = base (i+1) ∧
      range (fun t : unitInterval => polygonalPoint s (base i) (codes i) t) ⊆ S) →
    Continuous (clampedChain k (fun i => polygonalPoint s (base i) (codes i))) ∧
      range (clampedChain k (fun i => polygonalPoint s (base i) (codes i))) ⊆ S

/-- Pure finite recursion: successful local surgeries give exactly F14's
chronological states, and keep each operation in the initial physical cell.
The three local surgery interfaces are premises, not additional gaps. -/
def FiniteTrace : Prop :=
  BridgeSplitting → RingSplitting → SplitInheritance →
  ∀ (n : ℕ+) (M : ST1.Decorated n) (p fuel : ℕ) (c : F14.DiskCode)
    (T : EmbeddedDisk M), c.WellFormed → Represents c T.filling → DiskGeometry T →
    let states := embeddedSegment p fuel c T
    states.length = (F14.runSegment p fuel c).word.length + 1 ∧
    (0 < fuel → F14.InBand p c.perimeter → c ≠ .point → 1 < states.length) ∧
    ∀ i, i+1 < states.length →
      let A := states[i]?.getD T
      let B := states[i+1]?.getD A
      let d := (F14.DiskCode.retained^[i]) c
      d.WellFormed ∧ DiskGeometry A ∧ DiskGeometry B ∧
        retainedEmbedding d A = some B ∧ advanceRegion d A ⊆ T.cell

end CriticalFK.P506
