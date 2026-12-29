import CriticalFK.P801Plan
import CriticalFK.P203GenerationPairings
import CriticalFK.P204OffWall

/-! Separate finite-generation observations, their analytic decoding, and
the through-wall uniqueness step. All sample predicates are on WallSample. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P1025
open S10

abbrev MeanTable := ℕ → ℕ × ℕ → ℝ

/-- The real lift is normalized at the SAME wall for both sides. -/
def sideMeans (J : AuxiliaryField) (W : S10.Wall) (s : Side) : MeanTable :=
  P203.generationPairings (sideWindow W s) (W.datum s)
    (restrictField (sideWindow W s) (liftAtWall J W))

/-- Geometric identifiability of the finite mean tables; no reconstruction
or convergence is part of this predicate. -/
def GeometricMeans (G : Set WallSample) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, x.2 = y.2 →
    ∀ W, Occurs x.2 W → ∀ s, sideMeans x.1 W s = sideMeans y.1 W s

/-- A family of deterministic decoders, one per marked side. No joint
measurability in the random domain is assumed or needed for the final
standard-Borel factorization. The common conull set is essential. -/
def DecodableMeans (G : Set WallSample) : Prop :=
  ∀ (W : S10.Wall) (s : Side), ∃ R : MeanTable → Fld (sideWindow W s),
    ∀ x ∈ G, Occurs x.2 W →
      R (sideMeans x.1 W s) = restrictField (sideWindow W s) (liftAtWall x.1 W)

/-- These hypotheses permit removal of a distribution supported on the
selected wall. They concern every occupied wall, not invalid list entries. -/
def RemovableSample (x : WallSample) : Prop :=
  ∀ W, Occurs x.2 W → W.Valid ∧
    LiftAtWall x.1 W (liftAtWall x.1 W) ∧
    NegativeRegularity (liftAtWall x.1 W) ∧
    SmallCarpet ⊤ (pt ⁻¹' W.loop.trace)

theorem eq_of_sideMeans (hR : U6_1c_removal)
    {G H : Set WallSample} (hg : GeometricMeans G) (hd : DecodableMeans H)
    {x y : WallSample} (hxG : x ∈ G) (hyG : y ∈ G)
    (hxH : x ∈ H) (hyH : y ∈ H) (he : x.2 = y.2)
    (hx : RemovableSample x) (hy : RemovableSample y)
    (hn : ∃ W, Occurs x.2 W) : x.1 = y.1 := by
  obtain ⟨W, hW⟩ := hn
  have hW' : Occurs y.2 W := he ▸ hW
  obtain ⟨hv, hl, hr, hs⟩ := hx W hW
  obtain ⟨_, kl, kr, _⟩ := hy W hW'
  have hf : liftAtWall x.1 W = liftAtWall y.1 W := by
    apply P204.eq_of_wall_restrictions hR hv hs hr kr
    intro s
    obtain ⟨R, hR⟩ := hd W s
    rw [← hR x hxH hW, ← hR y hyH hW', hg x hxG y hyG he W hW s]
  exact hl.1.symm.trans ((congrArg (reduceField commonPeriod) hf).trans kl.1)

end CriticalFK.P1025
