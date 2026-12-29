import CriticalFK.P701Defs

/-! P1625: what it means that ONE reading of Lemma 7.20 serves also the tests which are moved by w ↦ z + a w. `I01.IsProfileReading` fixes
the map R only at the signatures which surfaces have; nothing in it says that R reads moved places as the profiles of moved tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1625
open I01

/-- The places of the preimages under w ↦ z + a w: a piece seen through this map meets the i-th union of balls if and only if
the piece meets some rational union of balls inside the image of the i-th one. -/
def movedPlaces (z a : ℂ) (w : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun r i =>
  decide (∃ i', ballUnion i' ⊆ P701.affineSphere z a '' ballUnion i ∧ w r i' = true)

/-- The local signature seen through w ↦ z + a w: type, entries and values stay, the places move. -/
def movedSignature (z a : ℂ) (σ : LocalSignature) : LocalSignature := (σ.1,σ.2.1,movedPlaces z a σ.2.2)

/-- One map R of Lemma 7.20 serves all similarities: it reads the profiles in K also where the places of the block are seen
through w ↦ z + a w; what it finds are the profiles of the moved tests. -/
def IsMovedReading (Φ : UnitReading) : Prop :=
  ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∃ R : LocalSignature × BlockPayload → SurfaceProfiles, ReadsProfiles Φ g K (fun _ _ => R) ∧
      ∀ z a : ℂ, a ≠ 0 →
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
        (L : BlockLimits Ω), IsSurfaceBlocks κ x T (stageReaders Φ T) L →
        ∀ c : FiniteChartCode, c.Separable → ∀ b, ∀ᵐ s ∂allChartMeasure x.primary c,
          BlockProtects g x c b ((fun w => z + a * w) '' K) s →
            R (movedSignature z a (localSignature g x L c b s),(L.actual c b s).2) =
              movedProfiles z a K (surfaceProfiles g x T s.1)

end CriticalFK.P1625
