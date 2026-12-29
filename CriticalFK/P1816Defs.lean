import CriticalFK.P1758Gaps

/-! P1816: the repaired text of `P1758.CentralChance`. A free surface fixes only the CLASS of the law of sphere, central loop and height
(`IsRawSurfaceExtraction`); the chances need the law itself. It is known for the shared input law, where the sphere is glued from two
independent disks of one length (`S08.P5_9`, `P1637.Gap2`): clause `MixedPair`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1816
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1758
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-! `shape`, `MixedPair`: `I01DefsMixedPair`. Since K14 `P1758.CentralChance` and `P1758.FairColour` have the two texts below. -/

/-- Repaired text of `P1758.CentralChance`. -/
def CentralChance : Prop :=
  ∀ ℓ, IsLength ℓ → ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → MixedPair (inputLaw x) →
    ∃ (g : Shape) (Z : Place → ℝ≥0∞), Measurable Z ∧ ∀ B : Set (Place × Loop), MeasurableSet B →
      x.primary.law {ω | centred x ω ∈ B} = ∫⁻ X, Z X * ∫⁻ l, B.indicator (fun q => loopWeight g ℓ q.1 q.2) (X,l)
        ∂S08.loopCounting X.1.2 ∂x.primary.law.map (targetHeight x)

/-- The same repair of `P1758.FairColour`. -/
def FairColour : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → MixedPair (inputLaw x) →
    ∀ B : Set (Place × Loop), MeasurableSet B →
      x.primary.law {ω | centred x ω ∈ B ∧ markBlue (x.sphere ω)} = 2⁻¹ * x.primary.law {ω | centred x ω ∈ B}

end CriticalFK.P1816
