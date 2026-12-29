import CriticalFK.P147Geometry
import CriticalFK.P112Parent

/-! The terminal child interior is unavailable to the earlier trunk. This
uses the actual birth component and inverse clock, rather than a hull-capacity
estimate. No sign of the terminal jump is required. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P147
open S05

theorem rawCut_birth_spec {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ}
    {c : PinchDisk S05.D} (hc : rawCut γ d g n = some c) :
    rationalPoint n ∈ IGBlueprint.D ∧
    rationalPoint n ∈ bornRegion d g (rationalPoint n) ∧
    c.chart = componentChart (bornRegion d g (rationalPoint n)) ∧
    c.time = (birthTime d g (rationalPoint n)).toNNReal ∧
    c.root = parentTrace d g (birthTime d g (rationalPoint n)).toNNReal := by
  unfold rawCut at hc
  dsimp only at hc
  split_ifs at hc with h
  all_goals
    rw [← Option.some.inj hc]
    exact ⟨h.1, h.2.2.1, rfl, rfl, rfl⟩

theorem pinchChild_birth_spec {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ}
    {c : PinchDisk S05.D} (hc : (pinchRun γ d g).offspring n = some c) :
    rationalPoint n ∈ IGBlueprint.D ∧
    rationalPoint n ∈ bornRegion d g (rationalPoint n) ∧
    c.chart = componentChart (bornRegion d g (rationalPoint n)) ∧
    c.time = (quantumClock γ d g (birthTime d g (rationalPoint n)).toNNReal).toNNReal ∧
    c.root = parentTrace d g (birthTime d g (rationalPoint n)).toNNReal := by
  change (rawCut γ d g n).map (pinchChild γ d g) = some c at hc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨hD, hU, hchart, htime, hroot⟩ := rawCut_birth_spec ha
  exact ⟨hD, hU, hchart, congrArg (fun t => (quantumClock γ d g t).toNNReal) htime,
    hroot⟩

/-- The strict inverse is at most any capacity time whose clock is already
greater than the requested quantum time. This needs no clock regularity. -/
theorem completeAt_le_of_lt_clock {γ : ℝ} {d : MarkedD} {g : Geometry}
    {u s : ℝ≥0} (h : (u : ℝ) < quantumClock γ d g s) : completeAt γ d g u ≤ s :=
  csInf_le (OrderBot.bddBelow _) h

theorem child_chart {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : (pinchRun γ d g).offspring n = some c) :
    P112.Cht (bornRegion d g (rationalPoint n)) c.chart := by
  obtain ⟨_, hU, hchart, _, _⟩ := pinchChild_birth_spec hc
  rw [hchart]
  apply P112.comp_chart (P103.pathTo d hg (birthTime d g (rationalPoint n)).toNNReal)
  · change ‖parentTrace d g (0 * _)‖ = 1
    rw [zero_mul]
    exact P112.trace_zero hd hg h0
  · rw [P103.range_pathTo]
    exact ⟨rationalPoint n, connectedComponentIn_subset _ _ hU, rfl⟩

/-- The full trace up to the capacity birth time avoids the child interior. -/
theorem child_interior_disjoint_past {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : (pinchRun γ d g).offspring n = some c) :
    Disjoint (c.chart '' IGBlueprint.D)
      (parentTrace d g '' Icc 0 (birthTime d g (rationalPoint n)).toNNReal) := by
  change Disjoint (c.chart '' Metric.ball 0 1) _
  rw [(child_chart hd hg h0 hc).bij.image_eq]
  exact disjoint_left.2 fun _ hx hy => (connectedComponentIn_subset _ _ hx).2 hy

/-- Before the child's quantum birth, the inverse clock cannot pass its
capacity birth. Thus the trunk cannot enter that child's interior. -/
theorem trunk_before_child_off {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : (pinchRun γ d g).offspring n = some c)
    {u : ℝ≥0} (hu : u < c.time) :
    (pinchRun γ d g).geometry.trunk u ∉ c.chart '' IGBlueprint.D := by
  have htime := (pinchChild_birth_spec hc).2.2.2.1
  have hclock : (u : ℝ) < quantumClock γ d g
      (birthTime d g (rationalPoint n)).toNNReal := by
    rw [htime] at hu
    exact Real.lt_toNNReal_iff_coe_lt.1 hu
  intro hx
  exact Set.disjoint_left.1 (child_interior_disjoint_past hd hg h0 hc) hx
    ⟨completeAt γ d g u, ⟨zero_le, completeAt_le_of_lt_clock hclock⟩, rfl⟩

/-- The root identity from `RegularAt` includes the terminal time as well. -/
theorem trunk_upto_child_off {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : (pinchRun γ d g).offspring n = some c)
    (hroot : c.root = (pinchRun γ d g).geometry.trunk c.time)
    {u : ℝ≥0} (hu : u ≤ c.time) :
    (pinchRun γ d g).geometry.trunk u ∉ c.chart '' IGBlueprint.D := by
  rcases hu.lt_or_eq with hu | rfl
  · exact trunk_before_child_off hd hg h0 hc hu
  · rw [← hroot, (pinchChild_birth_spec hc).2.2.2.2]
    intro hx
    exact Set.disjoint_left.1 (child_interior_disjoint_past hd hg h0 hc) hx
      ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩

/-- Both the terminal post interior and the terminal child interior are
excluded from every earlier quantum-time trunk point. -/
theorem trunk_disjoint_retained_pair {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : (pinchRun γ d g).offspring n = some c)
    (hroot : c.root = (pinchRun γ d g).geometry.trunk c.time)
    (ht : (c.time : ℝ≥0∞) < duration γ d g) {b : Component S05.D}
    (hb : IsComponentChart (targetComponent d g (completeAt γ d g c.time)) b.chart) :
    Disjoint ((pinchRun γ d g).geometry.trunk '' Icc 0 c.time)
      (b.chart '' IGBlueprint.D ∪ c.chart '' IGBlueprint.D) := by
  apply disjoint_left.2
  rintro x ⟨u, hu, rfl⟩ (hx | hx)
  · have htarget := hb.2.image_eq ▸ hx
    exact (targetComponent_subset_complement d g _ htarget).2
      ⟨completeAt γ d g u, ⟨zero_le, P103.completeAt_mono γ d g hu.2 ht⟩, rfl⟩
  · exact trunk_upto_child_off hd hg h0 hc hroot hu.2 hx

#print axioms pinchChild_birth_spec
#print axioms child_chart
#print axioms trunk_before_child_off
#print axioms trunk_upto_child_off
#print axioms trunk_disjoint_retained_pair

end CriticalFK.P147
