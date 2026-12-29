import CriticalFK.S17StatementsProfiles
import CriticalFK.S17StatementsRetests
import CriticalFK.S17StatementsUniform
import CriticalFK.S17StatementsShortcuts
import CriticalFK.S17StatementsGrowth
import CriticalFK.S17StatementsGrowthRepaired
/-! General deterministic and analytic lemmas, with the same explicit
hypotheses as the owner statements. These do not supply actual-model extraction
or modification hypotheses; those have separate closed obligations. -/
noncomputable section
namespace CriticalFK.I01
/-- D9.1 closed-record construction obligation, pp.156–157. Cofinal equality
of the owner's regularized upper/lower arrays supplies ProfileSandwich. This
proposition then yields eventual realization on the fixed extraction, uniformly
over every protected endpoint/range test. from: D7.3, L7.4. -/
def D9_1_closed_records : Prop := S17.D9_1_closed_records

/-- D9.certificates realization obligation, p.160. Protected subsequential
budgets produce coherent finite-mark certificates on the original extraction
once the closed-attainability input is established. No minimizer over expanding
compact protections is inferred. from: D9_1_closed_records, D7.3, L7.4. -/
def D9_certificates_realization : Prop := S17.D9_certificates_realization

/-- Construction obligation implicit in D9.1/E9.1: winding/traversal budgets
are measurable random variables on the actual countable finite-walk reader.
from: D7.3, L7.4, finite planar separation. -/
def passage_budget_measurable : Prop := S17.passage_budget_measurable

/-- U9.retest, p.157: strict comparisons re-pass buffered finite probability
tests under the ONE fixed prototype law. Reference cutoffs precede C,c and j.
Infinite lower comparison also excludes cheap winding circuits by marking a
positive-advance subarc, not by comparing coincident circuit endpoints.
from: D9.1, L2.10, U9.mesh, U9.traversal. -/
def U9_retest : Prop := S17.U9_retest

/-- U9.regularization, p.159: strict budgets pass through open spatial margins;
failed lower tests retain a compact ordered record on a deterministic extraction.
General probability form: a.s. eventual upper realization / lower record
exclusion gives the corresponding liminf probability inequality. This makes
no claim that raw minimum graph costs are continuous in a field or chart.
from: D7.3, L7.4, U9.retest. -/
def U9_regularization : Prop := S17.U9_regularization

/-- U9.uniform quantitative part, p.159: truncate one finite tag for the ENTIRE
countable vector. The probability bound is η+δ⁻¹q_i, simultaneously in i; it
does not assert simultaneous success at all labels. from: T7.24, C7.25, P8.1. -/
def U9_uniform_atoms : Prop := S17.U9_uniform_atoms

/-- U9.uniform selection part. The index type may include every extraction and
every integer offset. `works e q` is the specialized upstream P8.1 cover estimate
with failure q. Its countable-vector premise is what T7.24 plus the preceding
atomic estimate supply; separate finite supports for e do NOT supply it.
from: U9_uniform_atoms, T7.24, C7.25, P8.1. -/
def U9_uniform_tolerance : Prop := S17.U9_uniform_tolerance

/-- U9.uniform, p.159: finite joint-vector estimate and the uniform contrary-
extraction selection argument. from: U9_uniform_atoms, U9_uniform_tolerance. -/
def U9_uniform : Prop := S17.U9_uniform

/-- U9.rectangle-cut, p.161: first square exit and last parallel-midline crossing
select the half-square, with fixed tie order. A fixed positive width and compact
center range give a positive reference separation cutoff in probability.
Repair: no uniform bound is asserted for widths tending to zero.
from: U9.mesh, D7.3, D9.certificates, L2.10. -/
def U9_rectangle_cut : Prop := S17.U9_rectangle_cut

/-- The measurable rectangle event required by L9.5. The quantifier over the
compact continuous family of centers and all certificate records is retained.
from: D9.certificates, U9.rectangle-cut, L2.10. -/
def shortcut_event_measurable : Prop := S17.shortcut_event_measurable

/-- U9.shortcut-charge, p.161: absence of all c₁ shortcuts forces a c₂ charge,
where c<c₂<c₁. Sum only after the new positive charge bounds the number of
marked portions. The same sum of shell weights controls the reference chain.
This includes c=0. from: U9.rectangle-cut, U9.optima, U9.lower-chain,
D9.1, D9.certificates. -/
def U9_shortcut_charge : Prop := S17.U9_shortcut_charge

/-- L9.5, pp.160–161: a strict optimal-factor gap supplies positive-probability
fixed-width rectangle shortcuts on at least HALF the N+1 labels in [N,2N].
The constants depend on the fixed gap and geometry, and are chosen before all
later near-saturation tolerances. No independence between label events is used.
from: U9.factor-order, U9.offset, U9.uniform, P8.1, U9.rectangle-cut,
U9.shortcut-charge, U9.lower-chain, D9.certificates. -/
def L9_5_density : Prop := S17.L9_5_density

/-- U9.shift, pp.160–161: a fixed integer shift loses only boundedly many
labels and converts w_(i+m)=w_i*w_m. The statement stays general for arbitrary
good-label sets. It gives no assertion for m depending on N.
from: L9.5, U9.offset. -/
def U9_shift : Prop := S17.U9_shift

/-- L9.5, pp.160–161, full printed conclusion including fixed shifts.
from: L9_5_density, U9.shift. -/
def L9_5 : Prop := S17.L9_5

/-- E9.2, p.159. General deterministic record lemma, including explicit running
records and simultaneous fixed-offset ratios. Natural subtraction is used only
eventually after the record index exceeds the fixed offset.
from: L9.3 growth; proved general tools: F11.diagonal_records, F11.record_scales. -/
def E9_2 : Prop := S17.E9_2

/-- L9.3 growth, p.159, repaired generic interface.
The winding law must be asymptotically finite and have no mass at zero. These
are precisely the mesh/topological obligations behind the paper's high quantile.
from: L9.2, U9.uniform, U9.regularization, U9.traversal, U9.retest, E9.1,
U9.offset, U9.mesh. No growth or first-failure hypothesis is supplied. -/
def L9_3_growth_repaired : Prop := S17.L9_3_growth_repaired

/-- L9.3, p.159, final repaired aggregate. from: L9_3_growth_repaired, E9.2. -/
def L9_3_repaired : Prop := S17.L9_3_repaired

end CriticalFK.I01
