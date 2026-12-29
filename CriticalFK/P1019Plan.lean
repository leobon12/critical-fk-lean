import CriticalFK.P1019Lattice
import CriticalFK.P1019Bounded

/-! Three independent analytic obligations for `P801.Gap3`. The both-sign
clause (P1019Signs, from the named step `S43.U6_1a_signs`) and equal-domain
rigidity (P1019Rigidity) are finished. -/
set_option autoImplicit false
namespace CriticalFK.P1019

/-- STAR. For active cells `W ≤ Q` of the two trees, apply X6.Extremal in a
chart of `Q` with `A` the canonical ±2λ layer of `Q` and `B = Q \ W` with the
complete (s,t) record. The last clause of P801.JointLocality says that the mean
in `W` is the aligned height; the height gap puts all labels of `A` weakly on
one side of it. Fix `s, t`, the shift and the side (countably many), freeze `Q`
by P38CellTransfer / P202.fibre_cell, and reveal the field off the event.
A countable dense set of points and connectedness of `W` give ONE child.
Pattern of the last step: P1020.sideProbe_null (P1020Comparison); samples and
heights: P1019.ae_fullGibbs_sample, ae_hierarchy_height_lattice. The second
direction is the first one for the exchanged pair. -/
def Gap1 : Prop := S43.U6_1a → P801.JointLocality → X6.Extremal → StarComparison

/-- Mean bounds. Take `g, v` from P801.JointLocality. In a chart of `U` the
complements of the two cells are local sets with constant means `q` and `e`
(aligned); P25.mean_le (P25Mean) for both signs bounds the union mean at every
rational point, harmonic continuity at all points. Heights and shift take
countably many values (P1019.ae_hierarchy_height_lattice): work on each value
separately and reveal the field off the event `cellEvent`, so that the bound
of P25.mean_le is a constant. The second record lives in `V`: transfer it on
the overlap with P1019.aligned_restrict. -/
def Gap2 : Prop := S43.U6_1a → P801.JointLocality → MeanBounds

/-- Trace of a BOUNDED intersection mean. Choose one measurable chart of the
cell `E` (P38BoundaryChart) and a countable family of rational arcs and tests.
On these the field has the aligned boundary height (P38BoundaryHeight, its
proof with (0,1) replaced by rational arcs, through P38.ae_all_node_properties),
and `h - g` tends to 0, as its variance is at most the one of `E`
(P206.gaussian_noise_transported_trace, P206.transported_support_collar).
So `v` has the constant weak trace on every compact subarc in `Q`; `v` is
bounded and harmonic, hence extends continuously by this constant (Poisson
formula in a half disk). This is deterministic, thus serves ALL charts, angles
and tests simultaneously. -/
def Gap3 : Prop := S43.U6_1a → BoundedTrace

/-- The exact assigned statement `P801.Gap3` (quantitative STAR). -/
theorem Gap3_plan (hS : S43.U6_1a_signs) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    P801.Gap3 := fun hF hj he =>
  comparison_of_bounded hF hS (h1 hF hj he) (h2 hF hj) (h3 hF)

end CriticalFK.P1019
