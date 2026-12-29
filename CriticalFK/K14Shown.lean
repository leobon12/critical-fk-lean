import CriticalFK.I01DefsMixedPair
import CriticalFK.P705Target

/-! K14: the clause `P1816.MixedPair` for the embedded part of an input alone. The texts and proofs are those of `P1816Kernel` and `P1816Mixed`;
they stand here, below `P1637Defs`, because `P1637.EmbeddingExists` and `P1637.bare_of` need them now. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1816
open ST3 (Loop)
open S08 I01 P701 P1758

/-- What the embedded part shows in the chart `marks`. -/
def shown (E : EmbeddedPart) : MarkedTarget := markedTarget E.1.1 E.1.2

theorem shown_measurable : Measurable shown := P705.markedTarget_measurable.comp measurable_fst

/-- The right hand side of `MixedPair` for a function. -/
def mixedInt (ℓ : ST2.State × Loop → ℝ) (f : MarkedTarget → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ X : Place, ENNReal.ofReal (Real.exp (-4 * X.2)) *
    ∫⁻ l, loopWeight shape ℓ X l * ∫⁻ b, f (X.1,(l,b),X.2) ∂fairSide ∂loopCounting X.1.2 ∂sphereLoops.prod volume

/-- The clause of `P1637.EmbeddingExists`: the exact law of what the chart `marks` shows. -/
def MixedShown (ν : Measure EmbeddedPart) : Prop :=
  ∃ ℓ, IsLength ℓ ∧ ∃ c : ℝ≥0∞, ∀ B : Set MarkedTarget, MeasurableSet B → ν {E | shown E ∈ B} = c * mixedInt ℓ (B.indicator 1)

/-- The clause passes to the input: the tree plays no part. -/
theorem mixedPair_iff {Λ : Measure SurfaceInput} : MixedPair Λ ↔ MixedShown (Λ.map Prod.snd) := by
  have e : ∀ B, MeasurableSet B → Λ.map Prod.snd {E | shown E ∈ B} = Λ {v | markedTarget v.2.1.1 v.2.1.2 ∈ B} := fun B hB =>
    Measure.map_apply measurable_snd (shown_measurable hB)
  constructor
  · rintro ⟨ℓ,hℓ,c,h⟩; exact ⟨ℓ,hℓ,c,fun B hB => (e B hB).trans (h B hB)⟩
  · rintro ⟨ℓ,hℓ,c,h⟩; exact ⟨ℓ,hℓ,c,fun B hB => (e B hB).symm.trans (h B hB)⟩

/-- The form which `P1637.bare_of` needs (companion of `P1637.evenRed_of`). -/
theorem mixedPair_of {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] (L : Kernel Y EmbeddedPart) [IsSFiniteKernel L]
    {t : Y → S12.PrimaryInput} (ht : Measurable t) (h : MixedShown ((μ ⊗ₘ L).map Prod.snd)) :
    MixedPair ((μ ⊗ₘ L).map fun w => (t w.1,w.2)) := by
  have m : Measurable fun w : Y × EmbeddedPart => (t w.1,w.2) := (ht.comp measurable_fst).prodMk measurable_snd
  rw [mixedPair_iff, Measure.map_map measurable_snd m]
  exact h

end CriticalFK.P1816
