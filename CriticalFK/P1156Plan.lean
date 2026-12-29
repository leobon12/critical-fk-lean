import CriticalFK.P1156Assembly

/-! P1156: what is left of the descent of the first moments. The limit of the
records, the reduction to interior tests and the assembly are proved
(P1156Limit, P1156Assembly). The union theorem is not used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1156
open S10 P801 P1072

/-- Full law of the field given the record of ONE cell. For `s = i : t` condition on
all generation layers up to depth `t.length` (`P1165.weighted_fresh`, and
`P1165.node_read`: cell, height, activity are functions of these layers). The cell is
open and closed off the last layer, so the Green variance splits (`P201.gv_union`),
and a test off the cell is independent of the field in the cell. The layers of the
other branches are functions of the field in cells disjoint from the cell of `s`,
hence of the tests in `cellRecord`: so past layers are recorded up to null sets.
Tests crossing the wall: cut off inside the other cells, variance to 0. The mean as
one distribution: `P1072.fullRecordOn_of_scalar`, `P1072.meanVersion_of_scalar`.
Disk property: `P38.s43_ae_node_boundedDisk`; transfer to `Ω` by
`P1019.ae_fullGibbs_sample`, `P1019.fullGibbs_field_law`. `s = []`: the record is
trivial and the law is the one of the field. -/
def Gap1 : Prop := S43.U6_1a → CellKernel

/-- The record of a cell on `D ≤ cell` is seen off `D`. By CellKernel, for `u` with
support in `D` the variable `h (lapT U u)` is centred with variance not depending on
the record and uncorrelated with every test off `D` (`P1155.gv_lap`): hence the
Laplacian variables are independent of (events `F` of the statement) ∨ exterior record.
They generate, with the exterior record, all of `h` up to null sets: a vector
orthogonal to both kinds of tests lies in the energy space of every neighbourhood of
the closure (`Lib.N25_1` proper cut-offs, `norm_sq_proj_supportedEnergy`), and
`StableWindow` puts it into the one of `D` (for unions of discs: `P1155.dense`).
Since `F` is a function of `h` (`P1019.ae_fullGibbs_sample`), its indicator equals its
conditional expectation given the exterior record. Characters to set integrals:
`P1155.kill`, `P1155.pull` (P1155Char). -/
def Gap2 : Prop := S43.U6_1a → CellKernel → CellLocality

/-- The shift is read near the boundary of `O`, for ALL addresses at once. There are
tests `ψ n` of `O` with integral 1 and Green variance in `O` tending to 0: otherwise,
by duality (Hahn-Banach as in `P223.small_test`), the constant 1 would lie in the
Dirichlet space of the bounded set `O`, against `P201.poincare`. On the cell event
both cells lie in `O`, so by `P201.gv_mono` and CellKernel (for `h, T, s` and for
`k, R, t`) both `h (ψ n)` and `k (ψ n)` differ from recorded means by variables which
tend to 0 in mean square. Their difference is `shift * commonPeriod` (`P1131.lift_apply`).
So the shift is an almost sure limit of recorded variables along a subsequence; take
an integer version (`P1130.exists_integer_reading`, or `round` as in P1187Flags).
If `O` is empty the event is null. -/
def Gap3 : Prop := S43.U6_1a → CellKernel → ShiftRecorded

/-- Cut-offs, one cell after the other. Choose recorded `α` among countably many
cut-offs with compact support in the left cell, tending to 1 there: by CellKernel
`h ((1 - α) φ)` has conditional variance `greenCov (left cell)` of `(1 - α) φ`, which
tends to 0 by dominated convergence; so it is close to its recorded mean. For each of
the finitely many values of `α` (up to small probability) `α φ` is a test of `O`, so
`h (α φ) = k (α φ) - shift * commonPeriod * ∫ α φ` (`P1131.lift_apply`); cut again by
`β` in the right cell. What remains is `α β φ`, supported in the intersection. Use
finite unions `P201.fu` inside the cell to choose the cut-offs, `P201.meas_cpt` for
measurability, `P38.gff_second_moment` for square integrability. No regularity of the
boundaries is needed. -/
def Gap4 : Prop := S43.U6_1a → CellKernel → ShiftRecorded → Truncation

/-- Construct the enlarged records. Take `W' n` with values in the countable stable
family `P1150.exists_stable_family`, increasing in `n`, with closure inside
`finiteApprox n W` and exhausting `W` (least index, measurable for the joined record).
For a window `D` let `𝒜 D = flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k`, and let
`𝓐 n` be the measurable sets whose trace on (cell event) ∩ {W' n = D} is, up to a null
set, in `𝒜 D`, for every `D`. It is a sigma-algebra and contains the joined record by
CellLocality for both trees (closure of `D` lies in `O`, so in `U` and `V`, unless the
event is null); it is decreasing since `𝒜` is decreasing in `D`; it contains the stage
record since `W' n ≤ finiteApprox n W`, and off the event everything is allowed.
The interior law is `AdmissiblePair.markov` summed over the values `D`; harmonicity
of its mean kills Laplacians. -/
def Gap5 : Prop := S43.U6_1a → CellLocality → StageLaws

/-- Interior means are recorded. Let `v` be the harmonic mean of `h` given `𝓛` in `W`
(distribution by `kernelMean` on rational discs as in P1072Mean, harmonic by `harm`).
In the left cell the mean given its record is the height, in the right cell the height
minus the recorded shift (CellKernel). `P1187.nested_of_pair` gives `P1187.Nested` for
`v - constant` on both sides, `P1187.side_bound` the averaged errors, for windows moved
into the half-plane (`P1187.up`). The mean at `z` is then close to the weighted average
of whichever constant has the comparable conformal radius: this is `P1142.rec_point`
(P1142Pt) with `P1142.close_sum`, `P1142.mean_close`, `P1187.part_le` in place of the two
local sets; the average is a function of cells, heights and shift only. Components are
simply connected by `N4_6Component.simplyConnected_inter_component`. From points to
tests: Fubini over a countable dense set. -/
def Gap6 : Prop := S43.U6_1a → CellKernel → ShiftRecorded → InteriorRecorded

/-- The target from the six pieces. -/
theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) : CriticalFK.P1072.Gap2 := by
  intro hF hu
  have hk := h1 hF
  have hs := h3 hF hk
  exact gap2_outline hF (h4 hF hk hs) (h5 hF (h2 hF hk)) (h6 hF hk hs) hF hu

#print axioms Gap2_plan

end CriticalFK.P1156
