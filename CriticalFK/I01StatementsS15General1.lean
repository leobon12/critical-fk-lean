import CriticalFK.S15StatementsAdapters
import CriticalFK.S15StatementsBirth
import CriticalFK.S15StatementsBudgets
import CriticalFK.S15StatementsClocks
import CriticalFK.S15StatementsConclusions

/-! Closed analytic and deterministic owner statements. Model-facing records
are instantiated in the separate actual-experiment modules. -/
namespace CriticalFK.I01

/-- D8.1-EL, p.138, raw flag area normalization. There are 4n equilateral flags
of Euclidean area sqrt(3)/4. Normalized ST1.area is NOT interchangeable with it.
from: ST1 flag geometry; D7.3. -/
-- Owner: S15StatementsAdapters.D8_1_flag_area.
def D8_1_flag_area : Prop := S15.D8_1_flag_area

/-- D8.1-EL, p.138, bridge to derivative-based library EL: Lipschitz clocks
only. Singular continuous clocks retain the genuine arclength definition.
from: X-Rectifiable; D8.1-EL. -/
-- Owner: S15StatementsAdapters.D8_1_derivative_bridge.
def D8_1_derivative_bridge : Prop := S15.D8_1_derivative_bridge

/-- U8.2-conversion, p.139, actual critical edge measure. The selected version
is compared a.e. under its local GFF law, never pointwise on arbitrary junk fields.
from: T1.1, S04 critical boundary covariance, L7.21, L7.26. -/
-- Owner: S15StatementsAdapters.U8_2_conversion_boundary.
def U8_2_conversion_boundary : Prop := S15.U8_2_conversion_boundary

/-- U8.2-conversion, p.139, reference metric only. No Weyl rule for extracted
graph costs is inferred. The exponent is the fixed critical metric exponent ξ.
from: T1.1, critical strong metric Weyl/coordinate covariance. -/
-- Owner: S15StatementsAdapters.U8_2_conversion_metric.
def U8_2_conversion_metric : Prop := S15.U8_2_conversion_metric

/-- U8.2-overlap, p.142, exact permissible perturbation support. Outer circles
strictly outside the support see zero added field; coarser/neighbor circles use
this same inequality. Arbitrary local perturbations are NOT asserted harmless.
from: U8.2-delay, U8.2-harmonic; deterministic geometry. -/
-- Owner: S15StatementsAdapters.U8_2_overlap_support.
def U8_2_overlap_support : Prop := S15.U8_2_overlap_support

/-- D8.3-prototype, p.142. A nonzero sigma-finite source admits an equivalent
finite positive weighting; no normalization theorem is assumed in the constructor.
from: X-Measure. -/
-- Owner: S15StatementsAdapters.D8_3_prototype_weight.
def D8_3_prototype_weight : Prop := S15.D8_3_prototype_weight

/-- E8.1, p.145, elementary extended-order equivalence used by its glue lemma.
from: order completeness; no probability hypothesis. -/
-- Owner: S15StatementsAdapters.U8_5_scale_equivalence.
def U8_5_scale_equivalence : Prop := S15.U8_5_scale_equivalence

/-- U8.4-birth, p.144. A JOINT marked projection/payload reroot identity gives
the same supported conditional kernel after rerooting. This general uniqueness
lemma is used only after the exact-size identity has been proved for real atoms.
It does not infer a conditional independence from marginal cyclic symmetry.
from: exact joint reroot identity; uniqueness of disintegration. -/
-- Owner: S15StatementsBirth.U8_4_birth_disintegration.
def U8_4_birth_disintegration : Prop := S15.U8_4_birth_disintegration

/-- U8.5-record, pp.145–146. Positive sequences with zero liminf have diverging
record-low subsequences, controlling every fixed backward offset. One common
catalogue truncation can then precede the choice of a quantile probability.
This scalar portion is general; it assumes no shell/prototype theorem.
from: D8.3-quantile, T7.24, C7.25, U8.3-offset. -/
-- Owner: S15StatementsBudgets.U8_5_record.
def U8_5_record : Prop := S15.U8_5_record

/-- Common-vector quantifier order in U8.5-record. Catalogue truncation is
chosen before the countersequence index and ALL its readout labels.
from: T7.24, C7.25, U8.3-offset. -/
-- Owner: S15StatementsBudgets.U8_5_record_common.
def U8_5_record_common : Prop := S15.U8_5_record_common

/-- U8.5-charge, p.146. Grouping by N+1 LABELS gives a constant energy bound;
there is no factor counting the exponentially many spatial levels. General
finite packing lemma with all normalizations displayed (the harmless constant 4).
from: P8.1, U8.2-overlap, U8.3-buffer. -/
-- Owner: S15StatementsBudgets.U8_5_charge.
def U8_5_charge : Prop := S15.U8_5_charge

/-- U8.5-tight, p.146. Bounded expected counts at every fixed resolution yield
measurable increasing clocks and tight continuous path laws. This GENERAL
criterion also covers the projected small-energy flows after charge/advance.
No rectifiability or variation bound is assumed here (repair G6).
from: D8.3-quantile, U8.1-cylinder, U8.1-traffic, U8.5-charge, U8.5-advance. -/
-- Owner: S15StatementsBudgets.U8_5_tight_criterion.
def U8_5_tight_criterion : Prop := S15.U8_5_tight_criterion

/-- U8.5-occupation, pp.146–147. The limiting occupation measure satisfies
C sqrt(area), is finite, nonzero, and absolutely continuous. This criterion is
GENERAL and deliberately gives neither bounded nor L² occupation density.
from: U8.5-tight, U8.5-charge, U8.5-advance; X-Measure, X-Rectifiable. -/
-- Owner: S15StatementsBudgets.U8_5_occupation_criterion.
def U8_5_occupation_criterion : Prop := S15.U8_5_occupation_criterion

/-- U8.5-tight, p.146. Positive-resolution first exits terminate, are ordered,
and their number is controlled by the multiplicity-sensitive advance count.
from: uniform continuity of a continuous path on the closed unit interval. -/
-- Owner: S15StatementsClocks.U8_5_clock_exits.
def U8_5_clock_exits : Prop := S15.U8_5_clock_exits

/-- U8.5-tight, p.146. The explicit clock and its inverse are measurable in
the path, strictly increasing and continuous. Every fallback is inactive.
The base clock handles constant paths and resolutions with zero exits.
from: U8.5-clock_exits; uniform convergence of the summable clock series. -/
-- Owner: S15StatementsClocks.U8_5_clock_regular.
def U8_5_clock_regular : Prop := S15.U8_5_clock_regular

/-- U8.5-tight, p.146. A bound at ONE resolution gives a deterministic modulus
after the clock change. Only finitely many resolutions are bounded at a time.
from: U8.5-clock_exits, U8.5-clock_regular; the first-exit interval sandwich. -/
-- Owner: S15StatementsClocks.U8_5_clock_modulus.
def U8_5_clock_modulus : Prop := S15.U8_5_clock_modulus

/-- U8.5-tight, p.146. The actual explicit measurable reparametrization is
sufficient for tightness; no unspecified sample-dependent clocks are needed.
from: U8.5-clock_modulus, U8.5-tight's expected advance bounds; Prokhorov. -/
-- Owner: S15StatementsClocks.U8_5_clock_tight.
def U8_5_clock_tight : Prop := S15.U8_5_clock_tight

/-- Scalar last line of U8.5-transverse. Constants may depend on the selected
outcome/radius, but they are finite and independent of the discrete index.
from: U8.1-reciprocity. -/
-- Owner: S15StatementsConclusions.U8_5_transverse_product.
def U8_5_transverse_product : Prop := S15.U8_5_transverse_product

end CriticalFK.I01
