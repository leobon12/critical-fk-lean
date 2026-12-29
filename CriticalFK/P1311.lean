import CriticalFK.P1311Law

/-! P1311: `P552.Gap1`, up to the clause which the extraction contract lacks. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P1311
open I01

/-- `P552.Gap1` as typed, as soon as the contract gives balanced ring slices. -/
theorem Gap1_of_slices (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem)
    (hs : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
      ∀ᵐ ω ∂p.law, SliceBalance p ω) : CriticalFK.P552.Gap1 :=
  Gap1_of_contract (Gap1_repaired_of h1 h2) hs

end CriticalFK.P1311
#print axioms CriticalFK.P1311.Gap1_of_slices
#print axioms CriticalFK.P1311.limitCutoffs_of
