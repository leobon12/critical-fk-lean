import CriticalFK.S13DefsReference
import CriticalFK.S12DefsPrimary

/-! Interfaces for a common extraction. These records contain raw laws and
readout maps only. In particular density comparison, independence, reconstruction,
and measurability are NOT record fields. For the application `Y` is the upstream
primary input together with its chart, and `X` retains axes and nuisance trees. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S13

/-- Countably many raw readouts and hypothetical continuations on the same map.
No independence between its coordinates is built into this product carrier. -/
abbrev AugmentedPayload (Readout : Type) :=
  (ℕ → Readout) × (ℕ → S12.PrimaryInput)

example (r : ℕ → Unit) : AugmentedPayload Unit := (r, fun _ => S12.emptyPrimary)

structure ChartExperiment (B : ℕ) (X Y S U I G : Type)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    [MeasurableSpace U] where
  reference : Fin B → Measure (S × U)
  actual : Measure (X × (Fin B → U))
  parameter : Fin B → X → S
  entry : Fin B → X → I
  project : Fin B → U × I → G
  treeChart : X × (Fin B → U) → Y
  reconstruct : X × (Fin B → G) → Y
  read : Y → X × (Fin B → G)

namespace ChartExperiment
variable {B : ℕ} {X Y S U I G : Type}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
  [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]

/-- Conditions that make the canonical F08 version applicable; they are proved
separately for the actual extraction. No conditional-law assertion is included. -/
def BorelData (D : ChartExperiment B X Y S U I G) : Prop :=
  (∀ b, IsFiniteMeasure (D.reference b)) ∧
  (∀ b, Measurable (D.parameter b)) ∧ (∀ b, Measurable (D.entry b)) ∧
  (∀ b, Measurable (D.project b)) ∧ Measurable D.read

/-- Totalized reuse of F08's reference posterior. The fallback is never used
once `BorelData` is established; no new disintegration algorithm is introduced. -/
def productKernel (D : ChartExperiment B X Y S U I G) : Kernel Y (Fin B → U) :=
  if h : D.BorelData then
    letI := h.1
    (F08.posteriorKernel D.reference D.project h.2.2.2.1
      D.parameter h.2.1 D.entry h.2.2.1).comap D.read h.2.2.2.2
  else Kernel.const Y (Measure.dirac (fun _ => Classical.choice ‹Nonempty U›))

def prior (D : ChartExperiment B X Y S U I G) : Kernel X (Fin B → U) :=
  if h : D.BorelData then
    letI := h.1
    F08.priorKernel D.reference D.parameter h.2.1
  else Kernel.const X (Measure.dirac (fun _ => Classical.choice ‹Nonempty U›))

def joint (D : ChartExperiment B X Y S U I G) : Measure (Y × (Fin B → U)) :=
  D.actual.map (fun z => (D.treeChart z, z.2))

def revealed (D : ChartExperiment B X Y S U I G) :
    Measure ((X × (Fin B → G)) × (Fin B → U)) :=
  F08.reveal D.actual (F08.readings D.project D.entry)

def observable (D : ChartExperiment B X Y S U I G)
    (z : X × (Fin B → U)) : X × (Fin B → G) :=
  (z.1, F08.readings D.project D.entry z)

theorem productKernel_of_borel (D : ChartExperiment B X Y S U I G)
    (h : D.BorelData) :
    D.productKernel = @Kernel.comap _ _ _ _ _ _
      (letI := h.1; F08.posteriorKernel D.reference D.project h.2.2.2.1
        D.parameter h.2.1 D.entry h.2.2.1) D.read h.2.2.2.2 := by
  simp [productKernel, h]

end ChartExperiment
end CriticalFK.S13
