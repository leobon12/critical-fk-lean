import CriticalFK.P38LevelGeometry
import CriticalFK.P38BoundarySeparation
import CriticalFK.P38S43Assembly

/-! Disk existence assembled from the two remaining geometric estimates.
These estimates are explicit premises of helpers, not assumed conclusions
of U6.1a or additional hypotheses of the final P38 targets. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

theorem s43_ae_nestingGeometry_of_inside_shrink (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ)
    (hc : ∀ᵐ k ∂gffLaw U (fun _ => c), ChildClosureInside U c k)
    (hb : ∀ᵐ k ∂gffLaw U (fun _ => c), BranchesShrink U c k) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), NestingGeometry U c k := by
  filter_upwards [s43_ae_finite_large_levels h hU c,
    s43_ae_sibling_boundaries h hU c, hc, hb] with k hf hs hkc hkb
  exact ⟨finite_all_large_boundaries_of_branches hU.2 hf hkb,
    nesting_boundaries_disjoint hkc (fun s i j hi hj hij =>
      (hs s hi.1).2 i j hi hj hij)⟩

theorem s43_disk_exists_unique_of_inside_shrink (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U)
    (hc : ∀ᵐ k ∂gffLaw U (fun _ => 0), ChildClosureInside U 0 k)
    (hb : ∀ᵐ k ∂gffLaw U (fun _ => 0), BranchesShrink U 0 k) :
    ∃! ν : ProbabilityMeasure ST3.LoopCollection,
      S43.IsNestedCLE4In (onSphere U) ν :=
  s43_disk_exists_unique_of_geometry h hU
    (s43_ae_nestingGeometry_of_inside_shrink h hU 0 hc hb)

theorem nestingGeometry_branchesShrink {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U}
    (hg : NestingGeometry U c k) : BranchesShrink U c k := by
  intro f hf
  have hi : Function.Injective fun n : ℕ =>
      (⟨(f (n + 1)).val, by
        intro hn
        have hl := (f (n + 1)).property.1
        rw [hn] at hl
        simp at hl,
        (f (n + 1)).property.2⟩ : ActiveIndex U c k) := by
    intro n m he
    have hh := congrArg (fun s : ActiveIndex U c k => s.val.length) he
    have he : n + 1 = m + 1 := by
      simpa only [(f (n + 1)).property.1, (f (m + 1)).property.1] using hh
    omega
  let W (s : ActiveIndex U c k) := (nodeState U c k s).1
  have hbig := finite_large_cells_of_frontiers hU W
    (fun s => node_domain_subset_root U c k s) univ (by
      intro ε hε
      simpa only [mem_univ, true_and] using hg.1 ε hε)
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hfin := (hbig ε hε).preimage hi.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 2, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0)
  have hw : planeNodeWeight U c k (f (m + 1)) < ε := by
    apply lt_of_not_ge
    intro he
    have hmN := hN (show m ∈ (fun n : ℕ =>
        (⟨(f (n + 1)).val, by
          intro hz
          have hl := (f (n + 1)).property.1
          rw [hz] at hl
          simp at hl,
          (f (n + 1)).property.2⟩ : ActiveIndex U c k)) ⁻¹'
          {s | s ∈ univ ∧ ε ≤ Metric.diam (points (W s))} from ⟨mem_univ _, he⟩)
    omega
  simpa only [Real.dist_eq, sub_zero, planeNodeWeight,
    abs_of_nonneg Metric.diam_nonneg] using hw

#print axioms s43_ae_nestingGeometry_of_inside_shrink
#print axioms s43_disk_exists_unique_of_inside_shrink
#print axioms nestingGeometry_branchesShrink

end CriticalFK.P38
