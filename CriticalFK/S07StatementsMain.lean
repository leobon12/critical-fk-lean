import CriticalFK.S07DefsSigned
import CriticalFK.S07DefsEndpoints
import CriticalFK.S07StatementsLimits
import CriticalFK.S07StatementsIdentification
import CriticalFK.S07StatementsContacts
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Measurable chart, length, and intrinsic-clock extraction.
from: L4.7, measurable chart selectors, L5_6b. -/
def CriticalReadout_measurable : Prop := ∀ z ∈ F04.positiveQuadrant, CriticalReadoutMeasurable z

/-- P5.3, pp.53,63: the prescribed critical branch has the two-sided Cauchy
law, full-path pinch-marked jump disks, past-only marked remaining disks,
exact contacts and simple boundaries, read from the critical free field.
from: CriticalReadout_measurable, S44.Q17_law, P5_3_mixed. -/
def P5_3 : Prop := ∀ s u : ℝ, 0 < s → 0 < u → u < 1 →
  let z := (s * u, s * (1 - u))
  CriticalReadoutMeasurable z ∧ CriticalMarkedCuttingLaw (cutLaw z) (cutReadout 2) z ∧
    ∀ᵐ p ∂cutLaw z, let b := cutReadout 2 p
      ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b ∧
      MatchedJumps b ∧ IntrinsicClock (branchPath b)

def GoodCutBranch (b : CriticalBranch) : Prop :=
  ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b ∧ MatchedJumps b ∧ IntrinsicClock (branchPath b)

def P5_3_mixed : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, let b := cutReadout 2 p
  ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b ∧ MatchedJumps b ∧ IntrinsicClock (branchPath b)

/-- Legacy subcritical approximation interface; its endpoint law is unchanged. -/
def PrescribedRealization : Prop := ∀ z ∈ F04.positiveQuadrant,
  (∃ κ : Kernel CutSample (ℕ → CutSample), IsMarkovKernel κ ∧
    IsGeometricLimit z ((cutSampleLaw 2 z ⊗ₘ κ).map Prod.swap)) ∧
    ∃ γ starts, GoodSequence γ starts z ∧ FullExtraction γ starts z

end CriticalFK.S07
