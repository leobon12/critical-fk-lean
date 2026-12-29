import CriticalFK.S12StatementsLattices
import CriticalFK.S12StatementsAffine
import CriticalFK.S13StatementsConditioning
import CriticalFK.S13StatementsFiniteReference
import CriticalFK.S13StatementsDensity
import CriticalFK.S13StatementsSelection

/-! Closed analytic nodes of Sections 7.3--7.4. These assertions are genuinely
general algebra or integration lemmas. They do not stand in for any geometric
experiment, reference extraction, or actual density comparison. -/
noncomputable section
namespace CriticalFK.I01

/-- U7.9b, p.116. from: U7_6a; exact incidence and full stars. -/
def U7_9b : Prop := S12.U7_9b.{0}

/-- E7.1 (compiler identity), p.116. from: structural recursion on expressions.
This does not include the separate actual-slot semantic obligation. -/
def E7_1 : Prop := S12.E7_1

/-- U7.12b, p.119. from: F07.bounded_dimension_types. -/
def U7_12b : Prop := S12.U7_12b

/-- L7.13, p.120. from: F08.conditioning_independent_blocks. -/
def L7_13 : Prop := S13.L7_13

/-- D7.14, pp.120--121. from: countable normalization and sequential kernels. -/
def D7_14 : Prop := S13.D7_14

/-- D7.14-raw, p.120. from: geometric series; E5.1 normalization. -/
def D7_14_raw : Prop := S13.D7_14_raw

/-- D7.14-fiber, p.121. from: Gaussian summability on the integer lattice. -/
def D7_14_fiber : Prop := S13.D7_14_fiber

/-- D7.14-terminals, pp.120--121. from: S03 critical disk normalization; D7_14. -/
def D7_14_terminals : Prop := S13.D7_14_terminals

/-- D7.14-counts, p.120. from: positive Gaussian series. -/
def D7_14_counts : Prop := S13.D7_14_counts

/-- U7.4-gaussian, p.121. from: lattice Riemann sums and Gaussian tails. -/
def U7_4_gaussian : Prop := S13.U7_4_gaussian

/-- U7.4-gaussian-ratio, p.121. from: U7_4_gaussian. -/
def U7_4_gaussian_ratio : Prop := S13.U7_4_gaussian_ratio

/-- U7.4-weighted, pp.124--125. from: bounded continuous product tests. -/
def U7_4_weighted : Prop := S13.U7_4_weighted

/-- U7.4-weighted-integrate, p.125. from: Tonelli and kernel products. -/
def U7_4_weighted_integrate : Prop := S13.U7_4_weighted_integrate

/-- U7.4-selection, pp.126--127. from: countable measurable selection. -/
def U7_4_selection : Prop := S13.U7_4_selection

/-- U7.4-reservoir, pp.126--127. from: S03 volume local limit, parity,
and the exact sphere normalization. -/
def U7_4_reservoir : Prop := S13.U7_4_reservoir

/-- U7.4-volume, p.127. from: observable-kernel pushforward and Tonelli. -/
def U7_4_volume : Prop := S13.U7_4_volume

end CriticalFK.I01
