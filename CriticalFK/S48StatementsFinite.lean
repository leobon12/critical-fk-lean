import CriticalFK.S48DefsNear
import CriticalFK.S09DefsBoundary

/-! S48, statements about ONE finite disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48
open F14

/-- **F1a, pp. 71–72.** The exploration of a disk exists for almost every tape, and its split, word and
filled pieces are determined (the dart injections up to automorphisms of the pieces, so they are not compared).
from: S03.L3_2, S03.E3_3 (the decomposition of one step), S08.L5_10a. -/
def ExplorationExists : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᵐ x ∂finiteLaw k, (∃ b w l, Explores x b w l) ∧
    ∀ b w l b' w' l', Explores x b w l → Explores x b' w' l' →
      b = b' ∧ w = w' ∧ l.map Piece.filling = l'.map Piece.filling

/-- **F1b, p. 72, "Fresh fillings".** The split is uniform, the word is the stopped peeling word, and given these
the pieces with their tapes are independent; every DETACHED piece (number `< w.length`) is a critical disk of its perimeter with
a fresh tape. The last survivor is not fresh: the exploration has stopped there (`haltLaw`). Behind it the
readout `kid` gives a point with a fresh tape, which is `finiteLaw 0`.
from: ExplorationExists, S08.L5_10b, S03.E3_3, S03.boltzmann_probability. -/
def FiniteFresh : Prop :=
  ∀ k : ℕ, 2 ≤ k → AEMeasurable record (finiteLaw k) ∧ (finiteLaw k).map record =
    (wordLaw k).bind fun q => (Measure.infinitePi (pieceLaw q)).map fun f => (q.1, q.2, f)

/-- **F2a, "closed flag disk".** For every disk of positive perimeter the capped disk exists, is a sphere, its seam is a
simple closed curve, the flags of the disk and the initial vertices of its darts lie on the closed side, the red
point does not, and a frame exists. from: ST4.FiniteSetup (sphere, traces of interfaces), S03.U3_tutte, S03.U3_ring,
X-Schoenflies (P30, F06). -/
def CapSphere : Prop :=
  ∀ D : S08.Filling, 0 < D.1 → (∃ J : I01.JoinedDisk D.1 D.2, J.Exact) ∧
    ∀ J : I01.JoinedDisk D.1 D.2, J.Exact → Nonempty (Cap J ≃ₜ ST3.Sphere) ∧
      (∀ a, dartCell J a ⊆ capSide J) ∧ redPoint J ∉ capSide J ∧
      ∃ F : Frame D, F.cap = J ∧ F.place '' capSide F.cap = closedDisc

/-- **F2b.** Without macroscopic pinches (`S09.pinchEvent`, Lemma 5.12) there is a frame with all boundary labels
right; nothing is said about the inside. Two pinches which are far apart make this impossible: a flag at the
ring reaches the boundary vertex, and a pinch is ONE vertex. So the hypothesis cannot be dropped.
from: CapSphere, L5_12's geometry of nested pinches, NearHomeomorphism or X-Schoenflies directly. -/
def UnpinchedFrame : Prop :=
  ∀ y : LoopDisk, RegularDisk y → ∀ ε > 0, ∃ η > 0, ∃ K : ℕ, ∀ D : S08.Filling, K ≤ D.1 →
    D.2 ∉ S09.pinchEvent D.1 η → ∀ J : I01.JoinedDisk D.1 D.2, J.Exact →
      ∃ F : Frame D, F.cap = J ∧ BoundaryNear ε F y

/-- **F3, p. 73, "the longest surviving horizon".** After the side sum has been at most `δ k` it exceeds `ε k` again
only with probability of order `(δ/ε)²`. Hence the survivor and all late pieces are small, although nothing is
claimed about the end of the discrete path. The word weight is a raw product times `f(end)/f(start)`.
from: S08.E5_1, S03.E3_4 (asymptotics of `f`), first passage decomposition. -/
def TailSmall : Prop :=
  ∃ C : ℝ, ∀ δ ε : ℝ, 0 < δ → δ < ε → ∀ k : ℕ, 2 ≤ k →
    wordLaw k {q | ∃ i j c c', i ≤ j ∧ S08.runLengths q.1 (q.2.take i) = some c ∧
      S08.runLengths q.1 (q.2.take j) = some c' ∧ (c.perimeter : ℝ) ≤ δ * k ∧ ε * k ≤ c'.perimeter} ≤
      ENNReal.ofReal (C * (δ / ε) ^ 2)

/-- **C0, start of the induction** (depth 0: boundary and total area only).
from: UnpinchedFrame, S09.L5_12_fresh, NearMeasurable, S03.L3_5 (areas), S04.U4_3_intrinsic_version (area law and boundary length of the critical disk),
ST4.FiniteSetup. -/
def Start : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → Coupled T 0

/-- **C1.** For each finite disk nearness is an event up to null sets: all conditions are strict, so the
homeomorphisms may be taken from a countable dense family. Used to pass from "almost surely eventually
near" to "near up to probability `ε`".
from: S09.PositiveHomeomorphismDensity and the same for reflections (P181), separability of `ST3.ParametrizedLoop`,
measurable enumeration of loops (S07.LoopEnumeration_exists). -/
def NearMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω), IsDiskTree T →
    ∀ d ε, 0 < ε → ∀ x : FDisk, NullMeasurableSet {ω | Near T d ε x ω} T.law

end CriticalFK.S48
