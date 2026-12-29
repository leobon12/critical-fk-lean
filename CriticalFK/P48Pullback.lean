import CriticalFK.S01StatementsLimit
import CriticalFK.P48ChargeContinuity
import CriticalFK.P48PullbackMeasurable
import CriticalFK.P48MobiusTransport
import CriticalFK.P48NormalizationConvergence
import CriticalFK.P48MobiusMeasurable

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

/-- Smooth sphere coordinate changes act jointly continuously and measurably on round H⁻¹. -/
theorem U2_4_Pullback_of : CriticalFK.S01.U2_4_Pullback := by
  refine ⟨smoothSphereFunction_jet, ?_, ?_, chargedPullback_measurable,
    normalizingMap_smoothPositiveDiffeomorphism,
    normalizingMap_smoothDiffeomorphismConvergence, measurable_normalizingMap⟩
  · intro f hf
    exact ⟨testTransport_spec f hf, fun q H hM => chargedPullback_mobius q f H hM⟩
  · intro f g hf hg hfg H K hHK
    exact ⟨scalarPullback_tendsto f g hf hg hfg H K hHK,
      fun q hq => chargedPullback_tendsto f g hf hg hfg H K hHK q 2 hq⟩

end CriticalFK.P48
