import CriticalFK.P1167Defs
import CriticalFK.P38NodeDomains

/-! P1167: the bounded side of a wall. For the wall of a node it is the cell, and its
prescribed height is the height of the cell raised by the shift of the node. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1167
open S10 P38 P203 P1084

def innerSide (W : S10.Wall) : Side := if pole ∈ W.side .left then .right else .left

/-- The bounded side, as a measurable window. -/
def inner (W : S10.Wall) : Window := P202.sw (innerSide W) W

def innerDatum (W : S10.Wall) : ℝ := W.datum (innerSide W)

theorem measurable_inner : Measurable inner := by
  have h : inner = fun W => if pole ∈ W.side .left then P202.sw .right W else P202.sw .left W := by
    funext W; unfold inner innerSide; split_ifs <;> rfl
  rw [h]
  exact (P202.measurable_sw .right).ite measurableSet_pole_left (P202.measurable_sw .left)

theorem measurable_innerDatum : Measurable innerDatum := by
  have h : innerDatum = fun W => if pole ∈ W.side .left then W.datum .right else W.datum .left := by
    funext W; unfold innerDatum innerSide; split_ifs <;> rfl
  rw [h]
  exact (P206.measurable_datum .right).ite measurableSet_pole_left (P206.measurable_datum .left)

theorem isConnected_onSphere {C : Window} (hC : S43.BoundedDisk C) : IsConnected (onSphere C) := by
  obtain ⟨⟨f, hf⟩, -⟩ := hC
  exact hf.2.1.2

/-- A side which meets a bounded disk with the same boundary is this disk. -/
theorem side_eq_of_mem {W : S10.Wall} {C : Window} (hW : W.Valid) (hC : S43.BoundedDisk C)
    (ht : W.loop.trace = frontier (onSphere C)) {s : Side} {x : Sph} (hx : x ∈ onSphere C)
    (hs : x ∈ W.side s) : W.side s = onSphere C := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  have hd : Disjoint (onSphere C) W.loop.trace := by
    rw [ht]; exact (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere C)).symm
  rw [← hB.compA hs]
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (P202.isOpen_onSphere C) (isClosed_closure (s := onSphere C)).isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
      ⟨x, mem_connectedComponentIn (hd.subset_compl_right hx), hx⟩
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    refine connectedComponentIn_subset _ _ hy ?_
    rw [ht, (P202.isOpen_onSphere C).frontier_eq]
    exact ⟨hn.2, hn.1⟩
  · exact (isConnected_onSphere hC).isPreconnected.subset_connectedComponentIn hx
      hd.subset_compl_right

theorem mem_some_side {W : S10.Wall} {x : Sph} (hx : x ∉ W.loop.trace) :
    x ∈ W.side .left ∨ x ∈ W.side .right := by
  by_cases h : x ∈ W.left
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

theorem sides_disjoint (W : S10.Wall) : Disjoint (W.side .left) (W.side .right) :=
  disjoint_sdiff_right

theorem innerSide_eq {W : S10.Wall} {C : Window} (hW : W.Valid) (hC : S43.BoundedDisk C)
    (ht : W.loop.trace = frontier (onSphere C)) : W.side (innerSide W) = onSphere C := by
  obtain ⟨x, hx⟩ := (isConnected_onSphere hC).nonempty
  have hxt : x ∉ W.loop.trace := by
    rw [ht]
    exact fun h => (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere C)).le_bot ⟨h, hx⟩
  have hp : pole ∉ onSphere C := by rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hpt : pole ∉ W.loop.trace := by
    rw [ht, frontier_onSphere_of_bounded hC.2]
    rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  unfold innerSide
  split_ifs with h
  · rcases mem_some_side hxt with hl | hr
    · rw [side_eq_of_mem hW hC ht hx hl] at h
      exact (hp h).elim
    · exact side_eq_of_mem hW hC ht hx hr
  · rcases mem_some_side hxt with hl | hr
    · exact side_eq_of_mem hW hC ht hx hl
    · have h1 := (mem_some_side hpt).resolve_left h
      rw [side_eq_of_mem hW hC ht hx hr] at h1
      exact (hp h1).elim

theorem onSphere_inner {W : S10.Wall} (hW : W.Valid) :
    onSphere (inner W) = W.side (innerSide W) := by
  have hn : pole ∉ W.side (innerSide W) := by
    unfold innerSide
    split_ifs with h
    · exact fun h' => (sides_disjoint W).le_bot ⟨h, h'⟩
    · exact h
  unfold inner
  rw [P202.sw_eq hW]
  show IGBlueprint.pt '' points (sideWindow W (innerSide W)) = _
  rw [P209.points_sideWindow hW, image_preimage_eq_iff]
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (hn hx).elim
  | coe z => exact ⟨z, rfl⟩

theorem inner_eq {W : S10.Wall} {C : Window} (hW : W.Valid) (hC : S43.BoundedDisk C)
    (ht : W.loop.trace = frontier (onSphere C)) : inner W = C := by
  unfold inner
  rw [P202.sw_eq hW]
  apply TopologicalSpace.Opens.ext
  show points (sideWindow W (innerSide W)) = points C
  rw [P209.points_sideWindow hW, innerSide_eq hW hC ht]
  exact preimage_image_eq _ OnePoint.coe_injective

/-- On the plane the bounded side of every wall is a bounded disk. -/
theorem boundedDisk_inner {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) :
    S43.BoundedDisk (inner W) := by
  have hs := onSphere_inner hW
  have hn : pole ∉ onSphere (inner W) := by rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hf := (P205.sideChart_spec hW (innerSide W)).1
  refine ⟨⟨_, by rw [hs]; exact hf.1⟩, ?_⟩
  obtain ⟨B, hB⟩ := P205.side_twoSides hW (innerSide W)
  rw [← hs] at hB
  have hcl : pole ∉ closure (onSphere (inner W)) := by
    rw [hB.closureA]
    exact fun h => h.elim hn hp
  have ho : IsOpen (closure (onSphere (inner W)))ᶜ := isClosed_closure.isOpen_compl
  have hK := OnePoint.isOpen_iff_of_mem (show OnePoint.infty ∈ (closure (onSphere (inner W)))ᶜ from hcl)
  refine (hK.1 ho).2.isBounded.subset fun z hz => ?_
  simp only [mem_compl_iff, mem_preimage, not_not]
  exact subset_closure (mem_image_of_mem _ hz)

/-- The bounded side lies in every ball which contains the loop. -/
theorem inner_le_ball {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {n : ℕ}
    (hb : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) : inner W ≤ fieldBall n := by
  have hB := boundedDisk_inner hW hp
  obtain ⟨B, hs⟩ := P205.side_twoSides hW (innerSide W)
  rw [← onSphere_inner hW] at hs
  have hf : frontier (points (inner W)) ⊆ Metric.ball 0 ((n : ℝ) + 1) := by
    intro z hz
    have h1 : IGBlueprint.pt z ∈ W.loop.trace := by
      rw [← hs.frontierA, frontier_onSphere_of_bounded hB.2]
      exact mem_image_of_mem _ hz
    obtain ⟨w, hw, he⟩ := hb h1
    rwa [← OnePoint.coe_injective he]
  have hne : (points (inner W)).Nonempty := by
    obtain ⟨x, z, hz, -⟩ := (isConnected_onSphere hB).nonempty
    exact ⟨z, hz⟩
  intro z hz
  show z ∈ points (fieldBall n)
  rw [points_fieldBall, mem_ball_zero_iff]
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hB.2 hne
    (f := fun z : ℂ => z) ⟨differentiableOn_id, continuousOn_id⟩
  exact (hmax (subset_closure hz)).trans_lt (mem_ball_zero_iff.1 (hf hw))

theorem inner_nodeWall {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} {h : Fld U} {s : List ℕ}
    (hs : s ≠ []) (ha : ActiveNode U c h s) (hB : S43.BoundedDisk (nodeState U c h s).1)
    (hj : JordanTrace (windowBoundary (nodeState U c h s).1)) :
    (nodeWall U c h s).Valid ∧
      (nodeWall U c h s).loop.trace = frontier (onSphere (nodeState U c h s).1) ∧
      inner (nodeWall U c h s) = (nodeState U c h s).1 := by
  have h2 : (nestingLoopReader U c h s).IsSimple ∧ (nestingLoopReader U c h s).trace =
    frontier (onSphere (nodeState U c h s).1) := hj.reader_spec
  have hv := nodeWall_valid hU.2 s hs ha h2.1 h2.2
  have ht : (nodeWall U c h s).loop.trace = frontier (onSphere (nodeState U c h s).1) := by
    rw [nodeWall_loop U c h s hs]; exact h2.2
  exact ⟨hv, ht, inner_eq hv hB ht⟩

/-- The height of the cell, normalised by the shift, is the datum on the bounded side; and
the shift is a multiple of the period. -/
theorem innerDatum_nodeWall {U : Window} (hU : S43.BoundedDisk U) {m : ℤ} {h : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight m) h s →
      RootLabelSteps (nodeState U (integerHeight m) h s).1
        (nodeState U (integerHeight m) h s).2
        (restrictField (nodeState U (integerHeight m) h s).1 h))
    {i : ℕ} {s : List ℕ} (ha : ActiveNode U (integerHeight m) h (i :: s))
    (hB : S43.BoundedDisk (nodeState U (integerHeight m) h (i :: s)).1)
    (hj : JordanTrace (windowBoundary (nodeState U (integerHeight m) h (i :: s)).1)) :
    innerDatum (nodeWall U (integerHeight m) h (i :: s)) =
        (nodeState U (integerHeight m) h (i :: s)).2 + nodeShift U (integerHeight m) h (i :: s) ∧
      ∃ j : ℤ, nodeShift U (integerHeight m) h (i :: s) = j * commonPeriod := by
  obtain ⟨hv, ht, -⟩ := inner_nodeWall hU (List.cons_ne_nil i s) ha hB hj
  set c := integerHeight m with hc
  set W := nodeWall U c h (i :: s) with hWd
  obtain ⟨k, hk⟩ := node_height_lattice hh s ha.1
  have hi : (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 - 2 * heightGap ∨
      (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 + 2 * heightGap := hh s ha.1 i ha.2
  have hl : W.leftPoint = if (nodeState U c h s).2 < (nodeState U c h (i :: s)).2
      then pole else IGBlueprint.pt (rationalPoint i) := rfl
  have hlev : W.level = midpointResidue (nodeState U c h s).2 (nodeState U c h (i :: s)).2 := rfl
  have hin := innerSide_eq hv hB ht
  have hself : W.leftPoint ∈ W.side .left := mem_connectedComponentIn hv.2
  have hshift : nodeShift U c h (i :: s) = integerHeight W.level -
      ((nodeState U c h s).2 + (nodeState U c h (i :: s)).2) / 2 := rfl
  have hg := heightGap_pos
  have hper : ∀ e : ℤ, integerHeight ((m + 2 * k + e) % 4) - integerHeight (m + 2 * k + e) =
      ((-((m + 2 * k + e) / 4) : ℤ) : ℝ) * commonPeriod := by
    intro e
    have h1 : (((m + 2 * k + e) % 4 : ℤ) : ℝ) = ((m + 2 * k + e : ℤ) : ℝ) -
        4 * (((m + 2 * k + e) / 4 : ℤ) : ℝ) := by
      have := Int.emod_def (m + 2 * k + e) 4
      rw [this]; push_cast; ring
    unfold integerHeight commonPeriod
    rw [h1]; push_cast; ring
  rcases hi with hi | hi
  · have hlt : ¬ (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 := by rw [hi]; linarith
    rw [ite_eq_right hlt] at hl
    have hmem : IGBlueprint.pt (rationalPoint i) ∈ onSphere (nodeState U c h (i :: s)).1 :=
      mem_image_of_mem _ (rationalPoint_mem_cell ha.2)
    have hsl : innerSide W = .left := by
      have h1 := side_eq_of_mem hv hB ht hmem (hl ▸ hself)
      unfold innerSide
      rw [ite_eq_right]
      rw [h1]
      rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
    have hr : W.level = (m + 2 * k + (-1)) % 4 := by
      rw [hlev, hi, hk, ← midpointResidue_step]
      congr 1; push_cast; ring
    refine ⟨?_, -((m + 2 * k + (-1)) / 4), ?_⟩
    · unfold innerDatum
      rw [hsl, hshift, hi]
      show integerHeight W.level + Side.sign .left * heightGap = _
      simp only [Side.sign]; ring
    · rw [← hper, hshift, hr, hi, hk]
      unfold integerHeight; push_cast; ring
  · have hlt : (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 := by rw [hi]; linarith
    rw [ite_eq_left hlt] at hl
    have hsl : innerSide W = .right := by unfold innerSide; rw [ite_eq_left (hl ▸ hself)]
    have hr : W.level = (m + 2 * k + 1) % 4 := by
      rw [hlev, hi, hk, ← midpointResidue_step]
      congr 1; push_cast; ring
    refine ⟨?_, -((m + 2 * k + 1) / 4), ?_⟩
    · unfold innerDatum
      rw [hsl, hshift, hi]
      show integerHeight W.level + Side.sign .right * heightGap = _
      simp only [Side.sign]; ring
    · rw [← hper, hshift, hr, hi, hk]
      unfold integerHeight; push_cast; ring

end CriticalFK.P1167
