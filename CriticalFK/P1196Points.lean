import CriticalFK.P1064Plan
import CriticalFK.P203MixedValidity
import CriticalFK.P38PointCells

/-! P1196: a fixed point of the plane lies on no wall of a disk sample, and the
passage from the field sample space to the mixture of the two boundary phases. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1196
open S10 P38 P203 P1064

/-- The mixture is carried by the graph of the reader, so no measurability of the
property is needed. -/
theorem ae_mixed (hF : S43.U6_1a) {p : Bool} {R : ℕ}
    {P : Fld (fieldBall R) → WallSystem → Prop}
    (h : ∀ e, ∀ᵐ k ∂gffLaw (fieldBall R) (fun _ => diskBoundary p e),
      P k (signedDiskSystem (fieldBall R) (diskBoundary p e) k)) :
    ∀ᵐ x ∂mixedDiskSamples p R, P x.1 x.2 := by
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)), P x.1 x.2 :=
    (signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).ae_map_iff.2 (h e)
  exact ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (he false) _, Measure.ae_smul_measure (he true) _⟩

/-- A point on the wall of a node lies in the parent cell, hence in another child,
but siblings have disjoint closures. -/
theorem ae_disk_avoids (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (z : ℂ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), Avoids (pt z) (signedDiskSystem U c k) := by
  filter_upwards [ae_point_child_at_every_node hF.1 hU c z, ae_childClosureInside hF.1 hU c,
    s43_ae_sibling_boundaries hF hU c, s43_ae_node_jordanTrace hF hU c] with k hp hc hs hj
  intro W hW hz
  obtain ⟨s, hne, ha, rfl⟩ := (occurs_signedDiskSystem U c k W).1 hW
  have ht : (nestingLoopReader U c k s).trace = frontier (onSphere (nodeState U c k s).1) :=
    (hj ⟨s, hne, ha⟩).reader_spec.2
  rw [nodeWall_loop U c k s hne, ht] at hz
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨w, hw, he⟩ := hc s i ha (frontier_subset_closure hz)
  obtain rfl : w = z := OnePoint.coe_injective he
  obtain ⟨j, hja, hjz⟩ := hp s ha.1 hw
  have hmem : pt w ∈ onSphere (nodeState U c k (j :: s)).1 := mem_image_of_mem _ hjz
  by_cases hij : i = j
  · subst hij
    exact (disjoint_frontier_iff_isOpen.2 (sphereWindow_isOpen _)).le_bot ⟨hz, hmem⟩
  · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _
      (sphereWindow_isOpen _) hmem
    exact ((nestingDomainTree U c k hc fun s i j hi hj' h => (hs s hi.1).2 i j hi hj' h).siblings
      s i j ha hja hij).le_bot ⟨subset_closure hy2, subset_closure hy1⟩

theorem ae_mixed_avoids (hF : S43.U6_1a) (p : Bool) (z : ℂ) (R : ℕ) :
    ∀ᵐ x ∂mixedDiskSamples p R, Avoids (pt z) x.2 :=
  ae_mixed hF (P := fun _ S => Avoids (pt z) S)
    fun e => ae_disk_avoids hF (fieldBall_boundedDisk R) (diskBoundary p e) z

end CriticalFK.P1196
