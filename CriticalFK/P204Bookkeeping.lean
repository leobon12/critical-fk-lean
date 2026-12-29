import CriticalFK.P204Enumeration
import CriticalFK.P204Reduction

/-! HF9 and clauses 2--7 of the initial prescription. The only skeleton
input is U6.1b; sigma-finiteness here is on samples, not on arc shapes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace CriticalFK.P204

theorem initial_bookkeeping_of (h : S10.U6_1b)
    (p : Bool) (B : IGBlueprint.Window) (hB : S10.CoordinateBall B) :
    S10.ArcEnumerator B (S10.arcEnumeration B) ∧
    S10.IsArcIntensity p B (S10.arcIntensity p B) ∧
    IsSFiniteKernel (S10.arcIntensity p B) ∧
    S10.IsMarkedArcIntensity p B (S10.markedArcIntensity p B) ∧
    IsSFiniteKernel (S10.markedArcIntensity p B) ∧
    SigmaFinite (S10.arcCampbell p B) ∧
    (∀ᵐ x ∂S10.wallCampbell (S10.preliminaryLaw p),
      S10.ArcEnumeration B x.2 (S10.arcEnumeration B x.2)) :=
  initial_bookkeeping h componentEnumeration p B hB

end CriticalFK.P204
