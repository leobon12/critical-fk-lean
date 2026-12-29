import CriticalFK.P1758Root
import CriticalFK.P701FieldsLaw
import CriticalFK.P170Count
import CriticalFK.P1018Defs
import CriticalFK.P208Labels

/-! P1758: the five facts from which the exact local chances follow. Sphere, loops and central loop are seen in the chart of the
marks (`gaugeTarget .marks`, `gaugeLoop .marks`): there they are limits of the finite maps, whatever the embedding. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-! `Place`, `IsLength`, `loopWeight`: `I01DefsMixedPair`. -/

/-- Sphere with height, and central loop. -/
def centred {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : Place × Loop :=
  (targetHeight x ω,gaugeLoop .marks (x.sphere ω))

/-- (A) Given sphere, loops and height, the central loop is the loop l with chance g(e^h ℓ(l))/Z. The hypothesis `MixedPair`:
a surface fixes the law only up to null sets. -/
def CentralChance : Prop :=
  ∀ ℓ, IsLength ℓ → ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → P1816.MixedPair (inputLaw x) →
    ∃ (g : Shape) (Z : Place → ℝ≥0∞), Measurable Z ∧ ∀ B : Set (Place × Loop), MeasurableSet B →
      x.primary.law {ω | centred x ω ∈ B} = ∫⁻ X, Z X * ∫⁻ l, B.indicator (fun q => loopWeight g ℓ q.1 q.2) (X,l)
        ∂S08.loopCounting X.1.2 ∂x.primary.law.map (targetHeight x)

/-- (B) The colour of the first mark is a fair coin, independent of sphere, loops, height and central loop. Hypothesis `MixedPair` as in (A). -/
def FairColour : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → P1816.MixedPair (inputLaw x) →
    ∀ B : Set (Place × Loop), MeasurableSet B →
      x.primary.law {ω | centred x ω ∈ B ∧ markBlue (x.sphere ω)} = 2⁻¹ * x.primary.law {ω | centred x ω ∈ B}

/-- The real field with height h, seen through w ↦ z + r w with additional height τ. -/
def seen (z : ℂ) (r τ : ℝ) (X : Place) : PlaneField :=
  shift (MoT.S03F1.comp ⊤ (fun w => z + (r:ℂ) * w) (shift (ST2.localField 2 X.1.1.1) X.2)) (2 * Real.log ‖(r:ℂ)‖ + τ)

/-- The similarity w ↦ z + r w of the sphere. -/
def similar (z : ℂ) (r : ℝ) (hr : 0 < r) : ST3.Sphere ≃ₜ ST3.Sphere :=
  P38.affineSphere (r:ℂ) z (by exact_mod_cast hr.ne')

/-- (C) One Borel function reads the length of a loop in the ring from the field in the ring, at all scales. -/
def LocalLength : Prop :=
  ∃ Λ : Fld protoWindow × Loop → ℝ, Measurable Λ ∧ ∀ ℓ, IsLength ℓ → ∀ (z : ℂ) (r τ : ℝ) (hr : 0 < r),
    MarkFree (Metric.closedBall (z + r * 10) (4 * r)) → ∀ᵐ X ∂sphereLoops.prod (gaussianReal 0 1), ∀ i : Occurrence X.1.2,
      (occurrenceLoop i).trace ⊆ similar z r hr '' onSphere protoWindow →
        Λ (restrictField protoWindow (seen z r τ X),(occurrenceLoop i).map (similar z r hr).symm) =
          Real.exp τ * (Real.exp X.2 * ℓ (X.1.1,occurrenceLoop i))

/-- (D) The walls of the auxiliary field seen through a similarity are the walls seen through it. -/
def MovedWalls : Prop :=
  ∀ (z : ℂ) (r : ℝ) (hr : 0 < r), ∀ᵐ J ∂S10.auxiliaryLaw,
    P208.SameLoops (P1018.mapSystem (similar z r hr).symm (S10.walls false J))
      (S10.walls false (S10.scalarPullback ⊤ ⊤ (fun w => z + (r:ℂ) * w) (S10.localField ⊤ J)))

/-- (E) Only finitely many loops of the critical sphere are longer than ε. -/
def FewLong : Prop :=
  ∀ ℓ, IsLength ℓ → ∀ᵐ T ∂sphereLoops, ∀ ε : ℝ, 0 < ε → {i : Occurrence T.2 | ε < ℓ (T.1,occurrenceLoop i)}.Finite

end CriticalFK.P1758
