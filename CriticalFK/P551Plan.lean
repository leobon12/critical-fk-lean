import CriticalFK.P551Finite
import CriticalFK.P551Stability
import CriticalFK.P551Extraction

/-! P551: independent finite, probabilistic and transport obligations.
The assemblies retain the dependent local-type index and one common subsequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

/-- Prove measurability of the fixed-map fan interpreter as a function of its tape.
Use the countable FanCaller space in P551Readouts, P532.measurable_varying and
P532.measurable_fibres (P532Discrete), then induct on descendCaller addresses.
The least eligible target is handled by countably many first-success events;
callerNode paths use GMCTilings.measurable_of_forall_eval. Also prove independence
of unused area marks by induction on routeTrace fuel and descendCaller addresses. -/
def Gap1 : Prop := SeededFanBorel

/-- Prove joint finite compiler measurability, before evaluating any continuation tree.
Use the discrete models and finite-list recursion of P532Discrete/P532Measurability,
but vary the primary tape as well as marks; use P191.measurable_sigma_out over sizes.
Compiled rows/layouts are constants for a fixed chart. The four output families
are finite decisions, counts, step paths and transported tape coordinates; the
stopped entries also carry the two sign bits of their caller (`cutSign`). -/
def Gap2 : Prop := FiniteCompilerBorel

/-- Stabilize the finite genealogical keys and first eligible target indices.
Use PrimaryLabels in I01DefsPrimaryExtraction, the finite prefix and source/target
convergence there, and S08.P5_11 to exclude limiting endpoints and ties.
On eventual admissibility, induction over mosaicRequests identifies poolBirth
and targetPoolIndex; this concerns no interface signatures. -/
def Gap3 : Prop := MarkKeysStable

/-- Stabilize admissibility decisions and the finite boundary incidence/order data.
Use HasMosaicLimits, S08.P5_11 and FiniteFanRealization on pp.111--116,
for the free and the exact-size extraction alike.
Induct over the finite request list, excluding the null events of endpoint equality
and jump ties, then identify portSignature, transportSignature and transportRows.
Only ranks, signs and named endpoints occur; whole lattice boundaries do not
stabilize. See P551.code_eq_of_parts (P551Stability). -/
def Gap4 : Prop := BoundaryTypesStable

/-- Establish tightness of the scalar and word-path coordinates, for reference laws
and fixed-chart localized actual laws of marked primary data. Use P310Main/U7_4_gaussian for lattice
parameters, S08 route/bridge convergence, S09.P5_17 and I01.L7_2_joint; use
FiniteChartCompilation for actual scales. Compactify costs and volumes in ENNReal,
and apply InteractingSLE.Prokhorov.isTightMeasureSet_pi to the remaining coordinates.
The projections are in P551Extraction; continuation trees are excluded. -/
def Gap5 : Prop := ReferenceBaseTight ∧ ActualBaseTight

/-- Upgrade base-coordinate tightness by adding the compatible continuation trees.
Use S08.P5_11, S09.P5_17 and I01.L7_2_joint with compatible-route coupling to match
ranked jump disks, inherited targets and finite addresses. Prove each path-valued
node tight (including its J1 modulus), then use the countable-product theorem in
InteractingSLE/Foundations/Measure/Tightness. The base tightness is an INPUT,
so this estimate can be proved independently of Gap5. -/
def Gap6 : Prop :=
  (ReferenceBaseTight → ReferenceTight) ∧ (ActualBaseTight → ActualTight)

/-- Realize the stable limit of localized actual laws on the fixed product extension.
Use the supplied tightness/Borel facts, P551.finiteJointAt_measurable (P551Finite)
from FiniteFanRealization, and stable chart indicators. Diagonalize laws with the
countably generated base (tree, places, marks and chart indicators); its fixed marginal upgrades
weak convergence to all measurable base restrictions. Disintegrate and sample
with P191.noise (P191Couple) using the fresh tape in liftRaw. -/
def Gap7 : Prop := StableRealization

/-- Transport the complete raw contract through subsequences and a product projection.
Use P551.sameRawStages_restrict (P551Extraction) and Measure.map_map for stage laws;
transport primary joint convergence and spatial comparisons by composition with
StrictMono.tendsto_atTop. For the product projection preserve outer measures of
all inverse images, as in P534PrimaryTransport, including the stopped-source clause.
Push forward the neutral embedding kernel and recover mosaic limits from
MosaicLimitsExist when needed. No block limit is asserted. -/
def Gap8 : Prop := RawTransport

theorem ChartCodeStabilizes_plan (h3 : Gap3) (h4 : Gap4) : I01.ChartCodeStabilizes :=
  chartCode_of_stable_parts h3 h4

theorem ChartCutBorel_plan (h1 : Gap1) (h2 : Gap2) : I01.ChartCutBorel :=
  chartCut_of_core h1 h2

theorem BlockReadoutBorel_plan (h1 : Gap1) (h2 : Gap2) : I01.BlockReadoutBorel :=
  blockReadout_of_core h1 h2

theorem ChartMarkingFinite_plan (h2 : Gap2) : I01.ChartMarkingFinite :=
  chartMarking_of_core h2

theorem D7_14_extraction_actual_plan (h1 : Gap1) (h5 : Gap5) (h6 : Gap6) :
    I01.D7_14_extraction_actual :=
  reference_extraction_of_tight (reference_probability_of_fan h1) (h6.1 h5.1)

theorem BlockExtractionExists_plan
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) : I01.BlockExtractionExists :=
  blockExtraction_of_components (reference_probability_of_fan h1) (h6.1 h5.1)
    (chartCode_of_stable_parts h3 h4) (chartCut_of_core h1 h2)
    (blockReadout_of_core h1 h2) (chartMarking_of_core h2) (h6.2 h5.2) h7 h8

end CriticalFK.P551
