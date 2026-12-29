import CriticalFK.P1023Plan

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1102
open S10 P1023

abbrev LocalState (n : ℕ) := LocalAuxiliaryField (P203.fieldBall n) × WallSystem

def stateObservation (n : ℕ) (x : LocalState n) : JointLocalSpace n :=
  (x.1, P203.wallCounting x.2)

def StateGood (p : Bool) (n : ℕ) (x : LocalState n) : Prop :=
  ValidSystem p x.2 ∧ ∀ W, Occurs x.2 W →
    W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)

theorem measurable_stateObservation (n : ℕ) : Measurable (stateObservation n) :=
  measurable_fst.prodMk (P203.measurable_wallCounting.comp measurable_snd)

/-- Lift each limit through a finite dominating mixture of disk-list laws,
using its Radon--Nikodym derivative. The target need not be standard Borel. -/
def LocalLift : Prop := S43.U6_1a → ∀ (p : Bool) (ρ : LocalLaws),
  LocalLimits p ρ → ∀ n, ∃ μ : Measure (LocalState n),
    IsProbabilityMeasure μ ∧ μ.map (stateObservation n) = (ρ n : Measure _) ∧
    ∀ᵐ x ∂μ, StateGood p n x

/-- Glue standard Borel lists using countable codes for their counting
measures. Only the observed laws, rather than the list orders, agree. -/
def CompatibleLift : Prop := ∀ (p : Bool) (ρ : LocalLaws)
  (μ : ∀ n, Measure (LocalState n)),
  (∀ n, IsProbabilityMeasure (μ n)) →
  (∀ n, (μ n).map (stateObservation n) = (ρ n : Measure _)) →
  (∀ n, ∀ᵐ x ∂μ n, StateGood p n x) →
  (∀ n m, n ≤ m → (ρ m : Measure _).map
    (P203.jointLocalRestriction m n) = (ρ n : Measure _)) →
  ∃ P : Measure LocalSamples, LocalRealization p ρ P

theorem Gap3_of_outline (hl : LocalLift) (hc : CompatibleLift) : P1023.Gap3 := by
  intro hF p ρ hρ
  choose μ hp hm hg using hl hF p ρ hρ
  exact hc p ρ μ hp hm hg (fun _ _ h => localLimits_consistent hF hρ h)

end CriticalFK.P1102
