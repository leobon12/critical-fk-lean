import CriticalFK.P905Labels

/-! P905: the prescribed punctured-chart values also hold on the circle. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P905
open S49 S04

theorem circle_subset_closure_ring : boundaryCircle ⊆ closure (ring 0) := by
  intro w hw
  have hhalf : w ∈ IGBlueprint.Lib.GrownRing.cAnn (1 / 2) := by
    change (1 : ℝ) / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1
    rw [show ‖w‖ = 1 from hw]
    norm_num
  have hc := IGBlueprint.Lib.GrownRing.subset_closure_ann
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1) hhalf
  apply closure_mono (t := ring 0) ?_ hc
  intro x hx
  exact ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx.1, hx.2⟩

theorem extend_values (e : S08.SphereClosureMap) (M : ST3.Sphere ≃ₜ ST3.Sphere)
    (b : ℂ → ℂ) (z p : ℂ) (hz : ‖z‖ < 1) (hp : ‖p‖ = 1)
    (hb : ContinuousOn b (ring 0 ∪ boundaryCircle))
    (he : ∀ w ∈ ring 0, S08.closureExtension e (rootMap z (w / p)) =
      M.symm (pt (b w))) :
    ∀ w ∈ boundaryCircle, S08.closureExtension e (rootMap z (w / p)) =
      M.symm (pt (b w)) := by
  let T := ring 0 ∪ boundaryCircle
  have hnorm {w : ℂ} (hw : w ∈ T) : ‖w‖ ≤ 1 := by
    rcases hw with hw | hw
    · exact hw.2.le
    · exact (show ‖w‖ = 1 from hw).le
  have hsub : T ⊆ Metric.closedBall (0 : ℂ) 1 := fun _ hw =>
    mem_closedBall_zero_iff.2 (hnorm hw)
  let g := sideAut z p hz hp
  have hleft : ContinuousOn (fun w => S08.closureExtension e
      (rootMap z (w / p))) T := by
    have hc := (P495.closureExtension_continuous e).comp
      ((P88.autMap_cont g).mono hsub) (fun w hw =>
        mem_closedBall_zero_iff.2 (P88.autMap_le g (hnorm hw)))
    apply hc.congr
    intro w hw
    exact congrArg (S08.closureExtension e) (sideAut_map hz hp (hnorm hw)).symm
  have hright : ContinuousOn (fun w => M.symm (pt (b w))) T :=
    M.symm.continuous.comp_continuousOn
      (OnePoint.continuous_coe.comp_continuousOn hb)
  have he' : EqOn (fun w => S08.closureExtension e (rootMap z (w / p)))
      (fun w => M.symm (pt (b w))) T :=
    Set.EqOn.of_subset_closure he hleft hright subset_union_left
      (union_subset subset_closure circle_subset_closure_ring)
  exact fun w hw => he' (Or.inr hw)

theorem boundary_values : BoundaryValues := by
  intro v c
  constructor
  · exact extend_values (c.e false) v.M c.b c.z₁ _ c.first.mem
      (P91.label_mem _ norm_one _) c.inner.cont c.firstValues
  · exact extend_values (c.e true) v.M c.c c.z₂ _ c.second.mem
      (P91.label_mem _ norm_one _) c.outer.cont c.secondValues

#print axioms boundary_values
end CriticalFK.P905
