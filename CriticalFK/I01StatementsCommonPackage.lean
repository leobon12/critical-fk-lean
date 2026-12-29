import CriticalFK.I01StatementsConformalBridge
import CriticalFK.I01StatementsDiagonal
import CriticalFK.I01StatementsRawBuffers
import CriticalFK.I01StatementsOrdinary

/-! One named existence obligation with three law-specific projections.
These experiments are not equated: fixed size, freely mixed pair, and opposite
endmarks have genuinely different laws. Products may put them on one space. -/
noncomputable section
namespace CriticalFK.I01

/-- Common extraction package, pp.124--128,148--150,156.
from: SpatialArrayExtractionExists,ExactConformalInput,
RawSurfaceExtractionExists,RawDecoratedRecoupling,OrdinaryExtractionExists.
Each component retains the same actual readers and law within that experiment.
Every later result quantifies over the corresponding extraction predicate. -/
def CommonExtractionPackage : Prop :=
  CommonExtractionExists ∧ RawSurfaceExtractionExists ∧
    RawDecoratedRecoupling ∧ OrdinaryExtractionExists

theorem CommonExtractionPackage_of (he : SpatialArrayExtractionExists)
    (hc : ExactConformalInput) (hr : RawSurfaceExtractionExists)
    (hd : RawDecoratedRecoupling) (ho : OrdinaryExtractionExists) :
    CommonExtractionPackage :=
  ⟨CommonExtractionExists_of he hc,hr,hd,ho⟩

end CriticalFK.I01
