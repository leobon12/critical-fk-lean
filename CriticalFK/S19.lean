import CriticalFK.S19DefsSpine
import CriticalFK.S19DefsTree
import CriticalFK.S19DefsAnalysis
import CriticalFK.S19DefsBadTimes
import CriticalFK.S19DefsEndpoint
import CriticalFK.S19DefsExperiments
import CriticalFK.S19DefsCircuits
import CriticalFK.S19DefsCircuitRepair
import CriticalFK.S19StatementsAnalytic1
import CriticalFK.S19StatementsAnalytic2
import CriticalFK.S19StatementsSpine
import CriticalFK.S19StatementsGeometry
import CriticalFK.S19StatementsRecurrence
import CriticalFK.S19StatementsEndpoint
import CriticalFK.S19StatementsAssembly
import CriticalFK.S19Examples
import Mathlib.Tactic.Linarith

/-! Logical assembly only. None of the analytic/probabilistic targets is
claimed proved here. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

theorem L10_1_of (h : MedianExponentBound) : L10_1 := by
  intro ξ hξ
  have ht : Real.sqrt 2 < (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hb := h ξ hξ (3 / 2) ht (by norm_num)
  linarith

theorem D10_2_of (R : (p : ℕ) → DiskRealization p)
    (h : ∀ p, RealizesBalancedDisk p (R p)) : D10_2 := fun p => ⟨R p, h p⟩

theorem L10_3_of (J : ℕ) (h : AncestralAccess J) : L10_3 := ⟨J, h⟩

theorem L10_4_of (h₁ : StoppedDomination) (h₂ : StoppedFreshness) : L10_4 := ⟨h₁, h₂⟩

theorem L10_5_of (h₁ : U10_5_volume) (h₂ : SpineMomentConclusion) : L10_5 :=
  ⟨h₁.1, h₁.2.1, h₁.2.2.2.2.1, h₂⟩

theorem P10_6_of (h₁ : CrossingTight) (h₂ : ExpectedBandCounts)
    (h₃ : SimultaneousAncestry) : P10_6 := ⟨h₁, h₂, h₃⟩

theorem L10_7_of (h₁ : MarginalVolumeTransfer) (h₂ : LocalPrimalJoins)
    (h₃ : U10_7_degree) : L10_7 := ⟨h₁, h₂, h₃.2⟩

theorem D10_8_of (E : SegmentExperiment) (h : GoodEventMeasurable E) : D10_8 E := by
  intro p e c P k N he hc
  have hm := h p e c P k N he hc
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
  intro x t j hj
  unfold firstWitness at hj
  split_ifs at hj with hg
  · have heq := Option.some.inj hj
    exact heq ▸ Nat.find_spec hg

theorem P10_9_of (E : SegmentExperiment)
    (h : ∀ e c, e.Admissible E.xi → c.Admissible → ∀ B C : ℝ,
      0 < B → 0 < C → BadTimeBound E e c B C) : P10_9 E := h

theorem P10_10_of {Ω : Type} [MeasurableSpace Ω]
    (a : ℕ → ℝ) (J : JointExtraction Ω) (μ : Measure Ω)
    (h₁ : U10_10_contradiction (fun n => S18.scale a (S03.B (n + 1))))
    (h₂ : U10_10_diameter_sphere (fun n => S18.scale a (S03.B (n + 1))))
    (h₃ : U10_10_identification J μ (fun n => S18.scale a (S03.B (n + 1)))) :
    P10_10 a J μ := ⟨h₁, h₂, h₃⟩

end CriticalFK.S19
