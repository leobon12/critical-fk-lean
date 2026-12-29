import CriticalFK.P1169Walls

/-! P1169: the local trace system of a mixed disk sample from the traces of
the nodes. Every chart of a side is allowed, so also the chosen `sideChart`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1169
open S10 P38 P203 P1085

theorem frontier_region (W : Window) (e : Bool) :
    frontier (region W e) ⊆ frontier (onSphere W) := by
  cases e
  · exact Subset.rfl
  · show frontier (closure (onSphere W))ᶜ ⊆ _
    rw [frontier_compl]
    exact frontier_closure_subset

theorem local_traces (hF : S43.U6_1a) (ht : NodeTraces) {n R : ℕ} (hn : n ≤ R) (m : ℤ) :
    ∀ᵐ h ∂gffLaw (fieldBall R) (fun _ => integerHeight m),
      LocalTraceSystem n (reduceField commonPeriod (restrictField (fieldBall n) h))
        (signedDiskSystem (fieldBall R) (integerHeight m) h) := by
  have hU := fieldBall_boundedDisk R
  filter_upwards [ht _ hU (integerHeight m), ae_node_labelSteps hF.1 hU (integerHeight m),
    s43_ae_node_jordanTrace hF hU (integerHeight m)] with h hh hl hj W hW hball
  obtain ⟨s, hne, hs, rfl⟩ := (occurs_signedDiskSystem _ _ h W).1 hW
  cases s with
  | nil => exact absurd rfl hne
  | cons i s =>
    obtain ⟨h1, h2⟩ := hh i s ((s43_activeNode _ _ h _).2 hs)
    rw [s43_nodeState] at h1 h2
    rw [s43_nodeState] at h2
    have hr := (hj ⟨i :: s, hne, hs⟩).reader_spec
    have hv := nodeWall_valid hU.2 (i :: s) hne hs hr.1 hr.2
    obtain ⟨q, hq⟩ := node_sides hU.2 hl hs hr.1 hr.2
    refine ⟨shift (restrictField (fieldBall n) h) ((q : ℝ) * commonPeriod),
      (Quot.sound ⟨q, rfl⟩).symm, fun e => ?_⟩
    obtain ⟨a, ha, hd⟩ := hq e
    obtain ⟨hc, hci⟩ := P205.sideChart_spec hv e
    rw [hd]
    have hfr : frontier ((nodeWall (fieldBall R) (integerHeight m) h (i :: s)).side e) ⊆
        onSphere (fieldBall n) := by
      rw [ha]
      refine (frontier_region _ a).trans ?_
      refine Subset.trans (Eq.subset hr.2.symm) (Subset.trans ?_ (hball.trans ?_))
      · rw [nodeWall_loop _ _ _ _ hne]
        exact Subset.rfl
      · show S43.disk ((n : ℝ) + 1) ⊆ pt '' points (fieldBall n)
        rw [points_fieldBall]
        exact Subset.rfl
    refine trace_shift hc hfr (trace_restrict hc (fieldBall_mono hn) hfr ?_) _
    rw [ha] at hc
    cases a
    · exact h1 _ hc hci
    · exact h2 _ hc hci

theorem Gap2_of_traces (ht : NodeTraces) : P1085.Gap2 := by
  intro _ hF _ _ _ _ _ _ _ _ p n R hn
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)),
      LocalTraceSystem n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2 :=
    (signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).ae_map_iff.2
      (local_traces hF ht hn _)
  exact ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (he false) _, Measure.ae_smul_measure (he true) _⟩

end CriticalFK.P1169
