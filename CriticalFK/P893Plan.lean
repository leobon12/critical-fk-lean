import CriticalFK.P893Reflection

/-! Independent geometric and measure-theoretic steps for flat overlap.
The local analytic inversion and the countable gluing are already proved. -/

set_option autoImplicit false
noncomputable section

namespace CriticalFK.P893

/-- Normalize both charts into one half-plane coordinate and apply
patch_of_flattened (P893Reflection). At the shared point p choose a RingChart
by P626.disk_charts (P626Charts), with continuous boundary inverse from
P613.inverse_edge_inner/outer (P613Exterior). Its negative inverse sends p
to -1 in the disk. Compose with uncayley, omitting boundary points sent to 1;
P625.circle_edge (P625Flat) supplies the two EdgeCharts. Their equality in
this coordinate implies physical equality. -/
def Gap1 : Prop := LocalTransitions

/-- Compare the two physical measures on one given Patch, without loop
geometry. P223.edge_global (P223EdgeLocal) gives equality on real Borel
subsets; identify its pulled fields using S03S2.rest_chg, chg_comp, and
S03S2.chg_congr'. P291.CG supplies genuine limits, equivalently via
P62.Boundary.limit_restrict and P291.cg_chart. Continuity and injectivity
on the supported edges justify pushforward restrictions, using
P625.aem_supported; off-edge values need not be measurable. -/
def Gap2 : Prop := PatchCovariance

theorem Gap2_plan (g1 : Gap1) (g2 : Gap2) : CriticalFK.P721.Gap2 :=
  overlap_of_local g1 g2

end CriticalFK.P893

#print axioms CriticalFK.P893.Gap2_plan
