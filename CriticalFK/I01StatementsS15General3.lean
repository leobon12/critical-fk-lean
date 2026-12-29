import CriticalFK.S15StatementsGerms
import CriticalFK.S15StatementsLocal
import CriticalFK.S15StatementsPrototype
import CriticalFK.S15StatementsTrials

/-! Closed analytic and deterministic owner statements. Model-facing records
are instantiated in the separate actual-experiment modules. -/
namespace CriticalFK.I01

/-- Domination and quotient portion of U8.4-tail. The comparison is on ONE
fixed neighborhood and its decreasing sub-sigma fields; completions are retained.
from: X-Germ (reverse density martingale). -/
-- Owner: S15StatementsGerms.U8_4_tail_domination.
def U8_4_tail_domination : Prop := S15.U8_4_tail_domination

/-- General measure-class calculation used by the actual rotation statement.
from: X-Measure. -/
-- Owner: S15StatementsGerms.U8_4_rotation_transport.
def U8_4_rotation_transport : Prop := S15.U8_4_rotation_transport

/-- U8.2-localclass, pp.138–139. On strict ordinary inner patches the explicit
full-gauge critical cylinder representative and an ordinary GFF with an actual
free height have the SAME null sets, jointly with J modulo its single period.
This is two-way actual-height equivalence, the repair G8 to one-way pinned AC.
from: E2.5, L2.7, P5.9, P5.18; X-BES, X-Gaussian. -/
-- Owner: S15StatementsLocal.U8_2_localclass.
def U8_2_localclass : Prop := S15.U8_2_localclass

/-- U8.2-conversion, p.139. Charge two, perimeter exp τ, area exp(2τ),
critical reference metric exp(ξτ), inverse discrete perimeter-count unit,
and no multiplier for raw EL. These are fixed conversions before extraction.
from: T1.1, L7.21, L7.26, E7.2, U8.1-conformal. -/
-- Owner: S15StatementsLocal.U8_2_conversion.
def U8_2_conversion : Prop := S15.U8_2_conversion

/-- P8.1, pp.139–142. All-point aligned shells for a positive fraction of labels,
with finite measurable selections, exponential radii and per-label bounded overlap.
The general local-kernel formulation retains a SINGLE catalogue for all labels.
Localized prototype and target laws have explicit actual-height representatives.
from: U8.2-candidates, U8.2-tilt, U8.2-stops, U8.2-clumps,
U8.2-harmonic, U8.2-delay, U8.2-trials, U8.2-overlap, P5.16, L7.20. -/
-- Owner: S15StatementsLocal.P8_1.
def P8_1 : Prop := S15.P8_1

/-- U8.2-candidates, p.140. One truncation of a common finite catalogue works
at every label. A SINGLE enclosing-law density cutoff and a squared-likelihood
bound give the subsequent transport, without one factor per grid point.
from: T7.24, C7.25, L7.22, E7.2, U8.2-localclass; X-Gaussian, X-Measure. -/
-- Owner: S15StatementsLocal.U8_2_candidates.
def U8_2_candidates : Prop := S15.U8_2_candidates

/-- Density/CM portion of U8.2-candidates, kept in the same dependency packet.
A square-root bound is from an L² likelihood bound, with exact exp(C/2).
from: U8.2-candidates; X-Measure, X-Gaussian. -/
-- Owner: S15StatementsLocal.U8_2_candidates_transport.
def U8_2_candidates_transport : Prop := S15.U8_2_candidates_transport

/-- D8.3-prototype, pp.142–143. Positive finite weighting gives the equivalent
probability experiment, and the countable FIRST valid annulus gives measurable
positive finite measurements, including the fallback one. This general selection
packet is applied to the actual owner-supplied annular comparisons.
from: P5.9, P5.16, P5.18, P6.1, T7.17, L7.18, D7.3, U8.2-localclass. -/
-- Owner: S15StatementsPrototype.D8_3_prototype.
def D8_3_prototype : Prop := S15.D8_3_prototype

/-- U8.3-buffer, p.143. Mandatory subcrossings of a measured Jordan annulus
give a supported near-extremal charging density. Small EL gives a confined unit
flow; neither statement assumes topological approximation preserves EL.
from: P5.16, D7.3, L7.4, L7.20, U8.1-traffic, U8.1-cylinder. -/
-- Owner: S15StatementsPrototype.U8_3_buffer.
def U8_3_buffer : Prop := S15.U8_3_buffer

/-- D8.3-quantile, p.143. Canonical lower quantiles are positive finite, monotone,
and satisfy both slack inequalities even at atoms. Small measurements occur
on a positive-probability LIMSUP event (repair G5), not necessarily eventually.
from: D8.3-prototype, U8.3-buffer; X-Measure. -/
-- Owner: S15StatementsPrototype.D8_3_quantile.
def D8_3_quantile : Prop := S15.D8_3_quantile

/-- U8.2-harmonic, pp.141–142. The predictable-sampling bound needed BEFORE
conditioning on the whole circle path. Distinct stopping-time leaders, with at
most C₀N indices, have controlled forward increments simultaneously in every
fixed offset, with an allocated summable tail. Profiles must then be regressed,
not incorrectly treated as independent of their selecting path.
from: U8.2-clumps, U8.2-regression; X-Gaussian, X-BM. -/
-- Owner: S15StatementsTrials.U8_2_harmonic.
def U8_2_harmonic : Prop := S15.U8_2_harmonic

/-- Conditional Gaussian profiles: an operator bound on EVERY deterministic
sublist, together with a squared regression-mean bound, controls all but ηN
selected profiles. This is a general finite-dimensional Gaussian assertion;
means are retained explicitly, including under the terminal tilt.
from: U8.2-harmonic, U8.2-regression; X-Gaussian. -/
-- Owner: S15StatementsTrials.U8_2_harmonic_profiles.
def U8_2_harmonic_profiles : Prop := S15.U8_2_harmonic_profiles

/-- U8.2-delay, p.142. First passage from a W-lower level takes more than L
samples with reflection probability O((W+sqrt(log L))/sqrt L). The count form
uses separated label classes and a conditional bound, not marginal independence.
from: U8.2-clumps, U8.2-harmonic; X-BM. -/
-- Owner: S15StatementsTrials.U8_2_delay.
def U8_2_delay : Prop := S15.U8_2_delay

/-- U8.2-trials, p.142. Exterior-measurable selection preserves the actual
product law of local innovations and private pools. General kernel form, with
selection in the conditioning input, followed by the full stopped-grid assembly.
The second clause is the all-point conclusion after applying the other shell
packets to this same joint construction; it is not an input hypothesis.
from: U8.2-candidates, U8.2-stops, U8.2-clumps, U8.2-harmonic,
U8.2-delay, U8.2-overlap, T7.17, C7.25, L7.20, L7.22. -/
-- Owner: S15StatementsTrials.U8_2_trials.
def U8_2_trials : Prop := S15.U8_2_trials

/-- U8.2-overlap, p.142. At intersecting same-label enlarged disks, a bound on
level separation yields a uniform multiplicity. Perturbation stability is stated
as equality of the actual circle/delay data, not an arbitrary local Weyl change.
from: U8.2-delay, U8.2-harmonic. -/
-- Owner: S15StatementsTrials.U8_2_overlap.
def U8_2_overlap : Prop := S15.U8_2_overlap

/-- Fixed-N transfer: finite tests have one common eventual index. It is never
claimed uniformly in N, in all ring radii, or in an infinite shell collection.
from: L7.20; finite intersections of eventual statements. -/
-- Owner: S15StatementsTrials.U8_2_trials_finite_transfer.
def U8_2_trials_finite_transfer : Prop := S15.U8_2_trials_finite_transfer

end CriticalFK.I01
