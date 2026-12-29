import CriticalFK.S20StatementsDiscrete
import CriticalFK.S20StatementsGeometry
import CriticalFK.S20StatementsLaws
import CriticalFK.S20StatementsSparse

/-! Closed analytic and deterministic owner statements. Model-facing records
are instantiated in the separate actual-experiment modules. -/
namespace CriticalFK.I01

/-- L10.11 (persistence part), pp.180–181. A threshold-clear occurrence
sublist survives every exact S08 operation, including k=1,2 and j=0.
from: E3_3, E5_1. Root pinches never identify occurrence names. -/
-- Owner: S20StatementsDiscrete.L10_11_persistence.
def L10_11_persistence : Prop := S20.L10_11_persistence

/-- L10.11 (transfer tables), pp.180–181. The two ring insertion orientations
and the reversed negative-disk labels use the same prescribed corner rule.
from: E3_3, E5_1. Statements concern labeled occurrences before quotienting. -/
-- Owner: S20StatementsDiscrete.L10_11_transfer.
def L10_11_transfer : Prop := S20.L10_11_transfer

/-- L10.11, pp.180–181. Exact ordinary-list persistence and transfer.
from: E3_3, E5_1; decomposed into the two explicitly named parts above. -/
-- Owner: S20StatementsDiscrete.L10_11.
def L10_11 : Prop := S20.L10_11

/-- U10.3.helpers, p.182. Adaptive fresh queries retain the full independent
unopened-pool law; the current query cannot reread an exposed interior.
General countable-kernel form used after conditioning on the main skeleton.
from: L10_11, L10_4, E3_3. No independence under the tilted lift is asserted. -/
-- Owner: S20StatementsDiscrete.FreshQueryProduct.
def FreshQueryProduct : Prop := S20.FreshQueryProduct

/-- U10.5.localMass, p.191. Uniform constrained two-coordinate lattice lower
mass for the actual fair-side (5.1) law. from: E5_1, L5_10.
Repair: an inset box is fixed first; the lower bound is P^-2, not P^-1.
Every integer pair in that box is included, not an unstated sublattice. -/
-- Owner: S20StatementsDiscrete.U10_5_localMass.
def U10_5_localMass : Prop := S20.U10_5_localMass

/-- Additional upper lattice estimate needed in L10.12 and L10.14; the
functional Cauchy limit alone does not imply it. from: E5_1, X-LatticeStableLLT.
Both coordinates are updated by one shared fair side choice. -/
-- Owner: S20StatementsDiscrete.RawJointUpperMass.
def RawJointUpperMass : Prop := S20.RawJointUpperMass

/-- U10.3.ring, p.184. Unit-slope chunk comparison survives a polynomial
tilt and polynomially many queries. from: L5_10, E10_1, U10_3_scales.
General measure-domination form; it does not treat tilted runs as independent. -/
-- Owner: S20StatementsDiscrete.U10_3_ring.
def U10_3_ring : Prop := S20.U10_3_ring

/-- U10.5.stars, p.193. A family of closed flags sharing a vertex has
diameter at most twice the flag mesh, independently of degree; fixed adjacent
enlargements have a fixed multiple of this bound. from: P5_16.
General metric statement, using extended diameter so unbounded sets cannot
masquerade as diameter zero. -/
-- Owner: S20StatementsGeometry.U10_5_stars.
def U10_5_stars : Prop := S20.U10_5_stars

/-- Separate normalization obligations for the total raw-record measures.
from: E5_1, E3_3, the S03 Boltzmann normalization. -/
-- Owner: S20StatementsLaws.RawRecordLaws.
def RawRecordLaws : Prop := S20.RawRecordLaws

/-- Separate unused-fallback and normalization facts; no measurability or
existence fact is hidden in S13's total kernel constructor.
from: E5_1, S03 disk probability, product-kernel measurability. -/
-- Owner: S20StatementsLaws.HelperKernelFacts.
def HelperKernelFacts : Prop := S20.HelperKernelFacts

/-- General finite independent-factor normalization, including all-dummy
records and unused helper coordinates. from: finite product measure rules. -/
-- Owner: S20StatementsLaws.ReferenceNormalization.
def ReferenceNormalization : Prop := S20.ReferenceNormalization

/-- The declared sigma algebra really is the Borel algebra of the countable
product of local vector J1 paths and compactified coordinates. Observation
measurability is a separate obligation, not a pushforward convention.
from: S08 path-space measurability and countable product Borel facts. -/
-- Owner: S20StatementsLaws.TangentMeasurability.
def TangentMeasurability : Prop := S20.TangentMeasurability

/-- L11.1 (remaining tags), p.198. After positions are fixed only finitely
many types, coordinates, directions and prescription indices remain, with
log count O_d(1+N/L). from: E11_2 and the finite witness tag alphabet.
Near-link q positions and filling positions are explicitly excluded from this count. -/
-- Owner: S20StatementsSparse.L11_1_tags.
def L11_1_tags : Prop := S20.L11_1_tags

end CriticalFK.I01
