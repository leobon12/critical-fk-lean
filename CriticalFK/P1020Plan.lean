import CriticalFK.P801Plan
import CriticalFK.P1020Comparison

/-! Four independent remaining obligations for P801.Gap5. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1020

/-- Disintegrate at a fixed left parent using P38CellTransfer and the
full IntersectionRecord from BoundaryComparison. First remove E ⊆ Q by
TreeStar and P38.ae_childClosureInside. Use completed geometry events,
countably many addresses and one sign/lift, keeping the fresh marginal
unconditioned on success. BoundaryTraceOn recovers the aligned height. -/
def Gap1 : Prop := S43.U6_1a → P801.JointLocality → P801.BoundaryComparison →
  ¬ P801.CrosscutExclusion →
  ∃ (D : DiskSample) (M : MarkedIntersection D), 0 < D.P M.G

/-- Select a component and a prime-end chart of the marked intersection,
with its entire open marked arc on the positive real ray; P25.exists_chart
and N4_6ChartMeas give chart tools. Retain the field outside the component.
P801.BoundaryTraceOn and the
bounded harmonic maximum principle give nonnegative excess above 0,2λ. -/
def Gap2 : Prop := ∀ (D : DiskSample) (M : MarkedIntersection D),
  0 < D.P M.G → ∃ S : StepRecord D, 0 < D.P S.G

/-- Compose the ordinary SLE4 kernel with the COMPLETE StepRecord,
including the chart and excess. P25.std at (0,2λ), height λ, has weights
0,0; use P25.ker_char and P25.mn_spec for the full conditional mean.
Reveal the discarded side and the entire field on failure. The local
set is the complement of the surviving side. -/
def Gap3 : Prop := ∀ (D : DiskSample) (S : StepRecord D),
  0 < D.P S.G → ∃ (D' : DiskSample) (N : SideProbe D'), 0 < D'.P N.G

/-- Use P38.rootLayer_map, P25.lset, P25.pt_bound and P201.point_null
for the canonical ±2λ layer. P38.ae_cellsInside gives compact containment.
Use P25.comap_fieldH to retain conditional independence from the FULL
B-record; JointLocality.1 gives the union record after planar simple
connectivity of intersections. No SLE construction is needed here. -/
def Gap4 : Prop := S43.U6_1a → P801.JointLocality →
  ∀ (D : DiskSample) (N : SideProbe D), Nonempty (ComparisonLayer D N)

/-- Exact requested target, conditional on the four independently stated
obligations. The finished final contradiction uses X6.Extremal once. -/
theorem Gap5_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    P801.Gap5 := by
  intro hF hj hX hb
  by_contra hbad
  obtain ⟨D, M, hM⟩ := h1 hF hj hb hbad
  obtain ⟨S, hS⟩ := h2 D M hM
  obtain ⟨D', N, hN⟩ := h3 D S hS
  obtain ⟨C⟩ := h4 hF hj D' N
  exact (ne_of_gt hN) (sideProbe_null hX D' N C)

#print axioms Gap5_plan

end CriticalFK.P1020
