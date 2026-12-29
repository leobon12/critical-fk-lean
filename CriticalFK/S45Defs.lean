import InteractingSLE.Spec.Dimension.BoxCounting
import Mathlib.Analysis.Complex.Basic

/-!
# S45, definitions: good curves, in local form

Sources: arXiv 1809.02092, Section 1.2; Everything is said of a SET `c` in an open set `Ω`, on compact subsets of `Ω` and at small scales. So all notions are
local, pass to open subsets, to relatively clopen parts (subarcs, after removing their end points from `Ω`) and to
conformal images (statements in `S45Statements.lean`).

H2 (harmonic measure seen from a free ball) is not needed: with H1 for both curves, counting of disjoint subarcs replaces the
comparison of areas (`S45Statements.lean`, `U1_count`). The old notions are in `S45Old.lean`, for finished proofs only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology InteractingSLE.Dimension

namespace CriticalFK.S45

/-- The excursion of `c` through `p` in the open disk `B(z,R)`: a connected component. For a simple arc this is the
piece between two successive visits to the circle (`η(t;δ)` of the source is `piece c (η t) δ (η t)`). -/
def piece (c : Set ℂ) (z : ℂ) (R : ℝ) (p : ℂ) : Set ℂ := connectedComponentIn (c ∩ ball z R) p

/-- The excursions of `c` in `B(z,R)` which come to distance `r` from `z`. -/
def strands (c : Set ℂ) (z : ℂ) (r R : ℝ) : Set (Set ℂ) := {e | ∃ p ∈ c ∩ closedBall z r, e = piece c z R p}

/-- `c` is relatively closed in `Ω` and locally an open arc (no end points in `Ω`; several components and loops are
allowed). For a simple chord of the closed half-plane: `Ω = H`. -/
structure Arcs (Ω c : Set ℂ) : Prop where
  closed : IsOpen (Ω \ c)
  arc : ∀ x ∈ c ∩ Ω, ∃ U ⊆ Ω, IsOpen U ∧ x ∈ U ∧ ∃ g : ℝ → ℂ, IsEmbedding g ∧ range g = c ∩ U

/-- **H1**: the annulus between radii `ε` and `ε^β` is crossed a bounded number of times. -/
def H1on (Ω c : Set ℂ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ β ∈ Ioo (0 : ℝ) 1, ∃ M : ℕ, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ K,
    (strands c z ε (ε ^ β)).encard ≤ M

/-- The box dimension is below 2 on compacts. -/
def BoxDim (Ω c : Set ℂ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ d < (2 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (dyadicCount n (c ∩ K) : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ d

/-- A good curve in `Ω`. The area is zero by `dim`; the field is kept for the users. -/
structure Good (Ω c : Set ℂ) : Prop where
  arcs : Arcs Ω c
  h1 : H1on Ω c
  area : volume (c ∩ Ω) = 0
  dim : BoxDim Ω c

/-- The situation of Theorem 1.2 of the source, local form: `S` is a homeomorphism of the open set `Ω` onto its image (open
by invariance of domain), holomorphic off `c`; `c` has H1 and area zero, the image of `c` has H1 and dimension below 2.
(The dimension of `c` itself is not used, so it is not a field.) -/
structure Setup (Ω c : Set ℂ) (S : ℂ → ℂ) : Prop where
  isOpen : IsOpen Ω
  cont : ContinuousOn S Ω
  inj : InjOn S Ω
  hol : DifferentiableOn ℂ S (Ω \ c)
  arcs : Arcs Ω c
  h1 : H1on Ω c
  area : volume (c ∩ Ω) = 0
  h1' : H1on (S '' Ω) (S '' (c ∩ Ω))
  dim : BoxDim (S '' Ω) (S '' (c ∩ Ω))

end CriticalFK.S45
