import CriticalFK.S07DefsTilingCanonical
import CriticalFK.S07StatementsTiling

/-! The names `X_canonical` are the statements `X` of S07StatementsTiling, which carry the
text: the measurable loop enumeration, and "almost surely" on the coupling. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev OffspringBounds_canonical := OffspringBounds
/-- L5.8b, pp.65–66: fresh UNIFORM splitting gives strict negative-generation
contraction and finite positive-offspring power sums, with the exact beta cost.
No uniform contraction over deterministic splits is asserted.
from: L5_1, L5_6c, P5_7, L5_8a, X-Levy compensation and scaling. -/
def L5_8b_canonical : Prop := L5_8b

/-- L5.8c, p.66: shrinking siblings and both kinds of infinite rays give
uniform mesh in the ancestor chart and discovery of EVERY positive-diameter
nested CLE loop. Closed-disk, not merely open-disk, local finiteness is needed.
from: L4.9, P4.10, E4.1, L5_4b, L5_5, P5_7, P5_7b, L5_8b_canonical, X-SW-Soup, LoopEnumeration_exists. -/
def L5_8c_canonical : Prop := L5_8c

/-- L5.8d, p.66: the actual critical area annihilates the entire skeleton and
adds over jump interiors, simultaneously at every node. Repair: use the
special independent-Lebesgue-null-set property, not diffuseness alone.
from: L2.2, L2.7, L2.8, L4.4, L5_5, P5_7, P5_7b, X-MSW-CPI, X-SSW-Radii. -/
def L5_8d_canonical : Prop := L5_8d

/-- L5.8, pp.65–66: the actual same-field recursive cutting is a complete
shrinking tiling with exact area sums and one uniform-split contraction power.
from: P5_3, P5_7, P5_7b, L5_8a, L5_8b_canonical, L5_8c_canonical, L5_8d_canonical. -/
def L5_8_canonical : Prop := L5_8

/-- Measurability and total-mass check for the actual recursion/readout.
from: P5_7, measurable selected charts/labels, countable product construction, LoopEnumeration_exists. -/
def RecursiveReadout_measurable_canonical : Prop := RecursiveReadout_measurable


theorem L5_8_canonical_of (ha : L5_8a) (hb : L5_8b_canonical)
    (hc : L5_8c_canonical) (hd : L5_8d_canonical)
    (hm : RecursiveReadout_measurable_canonical) : L5_8_canonical := L5_8_of ha hb hc hd hm

end CriticalFK.S07
