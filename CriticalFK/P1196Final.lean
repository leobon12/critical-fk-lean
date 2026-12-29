import CriticalFK.P1196Sample
import CriticalFK.P1196Points

/-! P1196: `P1064.Gap3`, the forest of a disk sample read in a smaller ball. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1196
open S10 P38 P203 P801 P1064

/-- All facts hold together on the field sample space. -/
theorem ae_sample (hF : S43.U6_1a) (hB : BoundaryComparison) (hI : InnerTraces)
    (hO : OuterTraces) {U : Window} (hU : S43.BoundedDisk U) (p e : Bool) :
    ∀ᵐ k ∂gffLaw U (fun _ => diskBoundary p e),
      ∃ D, Sample p U (diskBoundary p e) k D := by
  filter_upwards [ae_signedDiskSystem_valid_phase hF hU p e,
    ae_signedDiskSystem_avoids_pole hF hU (diskBoundary p e),
    s43_ae_node_jordanTrace hF hU (diskBoundary p e),
    ae_node_labelSteps hF.1 hU (diskBoundary p e),
    P1076.ae_disk_regular hF hB hU (diskBoundary p e),
    hI U hU (diskBoundary p e), hO U hU (diskBoundary p e)]
    with k hv hp hj hl ⟨D, _, hd, hr⟩ hi ho
  have hact (s : List ℕ) : D.tree.active s ↔ ActiveNode U (diskBoundary p e) k s :=
    (P1076.realizes_active hd s).trans (s43_activeNode _ _ _ s)
  refine ⟨D, hv, hp, fun s hs ha => (hj ⟨s, hs, ha⟩).reader_spec.2, ?_, hact, ?_, ?_, hr, ?_, ?_⟩
  · intro i s ha
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (nodeState U (diskBoundary p e) k s).2 = integerHeight m := by
      obtain ⟨m, hm⟩ := node_height_lattice hl s ha.1
      exact ⟨_, hm⟩
    rcases hl s ha.1 i ha.2 with h | h
    · refine ⟨_, -1, Or.inr rfl, hm, ?_⟩
      rw [← hm]
      refine Eq.trans h ?_
      push_cast; ring
    · refine ⟨_, 1, Or.inl rfl, hm, ?_⟩
      rw [← hm]
      refine Eq.trans h ?_
      push_cast; ring
  · intro s ha
    have h := hd.2.1 s ((hact s).2 ha)
    change points (S43.nodeState U (diskBoundary p e) k s).1 = _ at h
    rw [s43_nodeState] at h
    exact P1076.open_eq_onSphere_of_bounded (D.tree.isOpen s)
      (node_domain_bounded hU.2 _ k s) h
  · intro s ha
    have h := hd.2.2 s ((hact s).2 ha)
    change _ = (S43.nodeState U (diskBoundary p e) k s).2 at h
    rwa [s43_nodeState] at h
  · intro s hs ha
    have h := hi s hs ((s43_activeNode _ _ _ s).2 ha)
    rwa [s43_nodeState] at h
  · intro i s ha
    have h := ho i s ((s43_activeNode _ _ _ _).2 ha)
    rwa [s43_nodeState, s43_nodeState] at h

theorem Gap3_of : P1064.Gap3 := by
  intro hF hB hI hO p
  refine ⟨fun n R hnR => ?_, fun z R => ae_mixed_avoids hF p z R⟩
  refine ae_mixed hF (P := fun k S =>
    LocalForest n (reduceField commonPeriod (restrictField (fieldBall n) k)) S) fun e => ?_
  filter_upwards [ae_sample hF hB hI hO (fieldBall_boundedDisk R) p e] with k ⟨D, hD⟩
  refine hD.localForest (fieldBall_mono hnR.le)
    (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)) ?_ ?_
  · rw [points_fieldBall]; exact Metric.ball_subset_closedBall
  · rw [points_fieldBall]
    exact Metric.closedBall_subset_ball (by exact_mod_cast Nat.add_lt_add_right hnR 1)

#print axioms Gap3_of
end CriticalFK.P1196
