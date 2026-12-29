import CriticalFK.S45Old
import CriticalFK.S45Statements

/-!
# S45, statements: parts U2 and U3 (packets HU3, HU4)

The four chords `X = adjLaw 4 l r`, `l, r ∈ {-1,0}` (`S47.Weight`), are good curves on compacts of the open half-plane.
Inputs of P272: `S47.Interior` (I), `S47.Boundary` (B), `S47.BoundaryPast`.
Glue: `S45GlueCurve.lean` (`goodChord_of`: `ArcsChord`, `H1Chord`, `BoxChord`, `AreaOfDim`). Nothing about H2 is needed; the old
statements (`MiddlePast`, `PorousChord`, ...) are in `S45Old.lean`, imported here for the finished proofs P303, P304 only.
All "almost surely" are about the law on curves; a property which is not known to be measurable is allowed (outer measure). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.S45

/-! ## U2: dimension -/

/-- Box count below dimension 2 (`15/8`). From: `InteractingSLE.WholeField.ae_tendsto_dyadicCount_trace_four` and
`exists_dyadicCount_trace_le` (every force word), transience of the chord. -/
def BoxChord : Prop := ∀ l r : ℝ, S47.Weight l → S47.Weight r →
  ∀ᵐ c ∂adjLaw 4 l r, BoxDim H c.finiteTrace

/-- Box dimension below 2 gives area zero. From: nothing. -/
def AreaOfDim : Prop := ∀ Ω c : Set ℂ, IsOpen Ω → BoxDim Ω c → volume (c ∩ Ω) = 0

/-! ## The return estimate (R) -/

/-- **(R), conformal geometry and union over the strands.** For every law on curves with the boundary estimate, every
conformal map `F` of `H` and every annulus whose inner disk is not inside `F(H)`: both ends of an unforced strand are
visited with probability at most `C' (s/R)^k'`. From: length-area in all strands together (the family of curves which
cross the annulus has modulus at most `2π / log(R/s)`), hence small capacity of the far ends and a cover of them by real disks
with small `∑ s_i^k`. -/
def FreeStrands : Prop := ∀ C k : ℝ, 0 < C → 0 < k → ∃ C' k' : ℝ, 0 < C' ∧ 0 < k' ∧
  ∀ μ : Measure Curve, μ univ ≤ 1 → CapBound C k μ → ∀ F : ℂ → ℂ, DifferentiableOn ℂ F H → InjOn F H →
    ∀ (z : ℂ) (s R : ℝ), 0 < s → s < R → ¬ ball z s ⊆ F '' H →
      μ (crossesUnforced F z s R) ≤ ENNReal.ofReal (C' * (s / R) ^ k')

/-- **(R), given the past.** From: `S47.BoundaryPast`, `FreeStrands`. -/
def ReturnPast : Prop := ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ l r : ℝ, S47.Weight l → S47.Weight r →
  ∀ S : PrefixStop, S.Valid → Conditional ((adjLaw 4 l r).restrict S.live) S.cut S.tail
    (fun past ν => ∃ U f w, IsComp (half \ past.trace) U ∧ ChordChart f U past.finish pole ∧ w.legal ∧
      HasLawOn (chordal 4 w) (fun d => d.map f) ν ∧ CapBound C k (chordal 4 w) ∧
      ∀ (z : ℂ) (s R : ℝ), 0 < s → s < R → ¬ ball z s ⊆ localCoord f '' H →
        chordal 4 w (crossesUnforced (localCoord f) z s R) ≤ ENNReal.ofReal (C * (s / R) ^ k))

/-! ## H1 -/

/-- Many crossings of one annulus are unlikely, with any power. From: `ReturnPast` at the successive crossing times, and the
count of forced crossings: with `n` = number of strands which separate the tip from `∞`, a crossing of an unforced strand
raises `n` by at most 1, a crossing of a forced one lowers it by 1. -/
def Tortuous : Prop := ∀ m > (0 : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ l r : ℝ, S47.Weight l → S47.Weight r →
  ∀ (z : ℂ) (s R : ℝ), 0 < s → s < R → closedBall z R ⊆ H →
    adjLaw 4 l r {c | (N : ℕ∞) ≤ (strands c.finiteTrace z s R).encard} ≤ ENNReal.ofReal (C * (s / R) ^ m)

/-- **H1** (Lemma 4.1 of the source). From: `Tortuous` (lattice points, Borel-Cantelli). -/
def H1Chord : Prop := ∀ l r : ℝ, S47.Weight l → S47.Weight r → ∀ᵐ c ∂adjLaw 4 l r, H1on H c.finiteTrace

/-! ## The conclusion for U4 -/

/-- The four chords are good. Glue: `goodChord_of`. -/
def GoodChord : Prop := ∀ l r : ℝ, S47.Weight l → S47.Weight r →
  ∀ᵐ c ∂adjLaw 4 l r, c.Simple ∧ halfChord c ∧ Good H c.finiteTrace

end CriticalFK.S45
