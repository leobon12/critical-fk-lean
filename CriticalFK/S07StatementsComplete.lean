import CriticalFK.S07DefsCompleteLimits
import CriticalFK.S07StatementsMain

/-! The names `X_complete` are the statements `X` (S07StatementsLimits, S07StatementsContacts,
S07StatementsIdentification, S07StatementsMain), which carry the text: complete coupled
limits on the sample space, and the target-completed trunk. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev LimitConclusion_complete := LimitConclusion
/-- L5.4a, pp.53–55: raw stable pairs, localized weighted measures and finite
past marked laws converge. Tiny-perimeter selected jumps exhaust the corner;
all selection cutoffs may depend on the requested error and terminal size.
from: P4.6, L4.7, L5_1, X-Levy, X-Kammerer. -/
def L5_4a_complete : Prop := L5_4a

/-- L5.4b, pp.55–56: actual closure maps are jointly tight and noncollapsed;
small offspring and the selected terminal post disk shrink in the parent.
from: L4.4, L4.5, L4.7, L4.9, P4.10, E4.1, L5_4a_complete, X-Devlin. -/
def L5_4b_complete : Prop := L5_4b

/-- L5.4c, pp.55–56: protected collar accesses control trunk oscillations and
complete loop tours. The extraction retains their common length time changes.
The planar no-finger step must be proved, not inferred from hull capacity.
from: L4.8, L4.9, P4.10, L5_4a_complete, L5_4b_complete, X-Levy. -/
def L5_4c_complete : Prop := L5_4c

/-- L5.4d, p.56: positive jump domains are distinct ordinary CLE4 interiors,
and their dense attachments exclude every nonempty constant trunk interval.
from: L5_1, L5_4a_complete, L5_4b_complete, L5_4c_complete, X-SW-Soup, X-SSW-Radii. -/
def L5_4d_complete : Prop := L5_4d

/-- L5.4, pp.53–57: every good subcritical sequence admits the joint
compact-survival limit, retaining closure maps, full tours and finite marked
laws. No terminal-duration convergence or critical-driver identification.
from: P4.6, L4.7, L5_4a_complete, L5_4b_complete, L5_4c_complete, L5_4d_complete. -/
def L5_4_complete : Prop := L5_4

/-- L5.5c, pp.59–60: every prescribed stack/tip/endpoint link has equal
physical images, on one event for ALL occurrence pairs, including equal minima.
from: D5_2, L4.8, L5_4b_complete, L5_4c_complete, L5_5a; strict margins then mesh exhaustion. -/
def L5_5c_complete : Prop := L5_5c

/-- L5.5d, p.60: the quotient-to-physical map is a homeomorphism; all source
occurrences map to their actual images. The closed-skeleton fiber cover and
global singleton regular fibers are substantive proof obligations.
from: L5_4b_complete, L5_4c_complete, L5_4d_complete, L5_5b, L5_5c_complete, SphereMap_homeomorphism, X-Engelking. -/
def L5_5d_complete : Prop := L5_5d

/-- L5.5, pp.57–60: physical equality is EXACTLY the contour relation, trunk
and jump boundaries are simple, and positive circles miss the outer circle.
from: D5_2, L5_4_complete, L5_5a, L5_5b, L5_5c_complete, L5_5d_complete. -/
def L5_5_complete : Prop := L5_5

/-- L5.6a, pp.60–61: Brownian-scale signed Bessel clocks, symmetric PV drivers
and nonzero excursions converge; the standardized driver stays independent of
the Liouville parent. Half-capacity convention: ∂t g=2/(g-W).
from: L5_4_complete, L5_5_complete, X-Levy, X-MSW-CPI, X-Kammerer. -/
def L5_6a_complete : Prop := L5_6a

/-- L5.6b, p.62: positive-loop counts recover intrinsic time, and the actual
geometry fixes every sign, magnitude, pinch and side. The a.s. count identity
is transferred by localization; transformed counts are not asserted Poisson.
from: L4.5, L5_1, L5_5_complete, L5_6a_complete, X-Levy. -/
def L5_6b_complete : Prop := L5_6b

/-- L5.6c, pp.62–63: remaining disks have their past-only two-mark kernel;
all jump disks have the whole-path product kernel, including future-dependent
length selections. Only abstract marked-surface tests are used.
from: P4.6, L4.7, L5_4_complete, L5_5a, L5_6b_complete, X-MSW-LQG, X-Kammerer. -/
def L5_6c_complete : Prop := L5_6c

/-- Identification step inside L5.6: the entire geometric readout is determined
by the parent and independent limiting driver, with the recovered length clock.
This is a proof obligation, not an extra hypothesis on the limiting law.
from: L5_6a_complete, L5_6b_complete, L5_5_complete, actual charge-2 pullbacks in L5_4b_complete. -/
def DriverReadout_identification_complete : Prop := DriverReadout_identification

/-- L5.6, pp.60–63: every geometric subsequential limit is the prescribed
independent critical branch, with its actual marked cutting laws.
from: L5_4_complete, L5_5_complete, L5_6a_complete, L5_6b_complete, L5_6c_complete, DriverReadout_identification_complete. -/
def L5_6_complete : Prop := L5_6

/-- Final approximation construction for each prescribed positive pair.
from: L4.7, L5_4_complete, L5_6_complete; subsequence identification, with no null conditioning. -/
def PrescribedRealization_complete : Prop := PrescribedRealization

/-- P5.3, pp.53,63: the prescribed critical branch has the two-sided Cauchy
law, full-path pinch-marked jump disks, past-only marked remaining disks,
exact contacts and simple boundaries, and is a limit of full subcritical tours.
from: L4.7, L5_4_complete, L5_5_complete, L5_6_complete, PrescribedRealization_complete. -/
def P5_3_complete : Prop := P5_3


end CriticalFK.S07
