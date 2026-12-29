import CriticalFK.I01DefsOrdinaryBasis
import CriticalFK.S18StatementsInterfaces

noncomputable section
open Set MeasureTheory IGBlueprint
namespace CriticalFK.I01

/-- Comparison versions, pp.156--160. from: ObservationMeasurability,
D7_3, L7_20_readout, L9_4, L2_10. The graph reader, offset maps, field and
DG metric all come from the SAME ordinary extraction. Patches and anchors
are the fixed rational basis, not supplied functions. -/
def Comparison_versions : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω),
      IsOrdinaryExtraction x → HasOrdinaryUnitTransport x →
      S18.Comparison_versions (x.comparison ξ D) ordinaryPatch ordinaryAnchor

/-- Countable ordinary profile vector, pp.127--128,156. from:
IsOrdinaryExtraction, U7_4_envelope_Borel. No uncountable endpoint infimum
is declared Borel merely because point evaluations are measurable. -/
def OrdinaryProfilesMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω),
    IsOrdinaryExtraction x → ∀ ξ i, Measurable (ordinaryProfiles x ξ i)

end CriticalFK.I01
