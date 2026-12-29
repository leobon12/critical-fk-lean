import CriticalFK.P215SweepTopology
import CriticalFK.P215Zero

/-! Small active cells give the holes required by ordered approximation. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P215
open S10

theorem spherical_diameter_control {U : Window}
    (hb : Bornology.IsBounded (points U)) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ V : Window, points V ⊆ points U → (points V).Nonempty →
      Metric.diam (closure (points V)) < δ → sDiam (closure (onSphere V)) ≤ r := by
  have hu := hb.isCompact_closure.uniformContinuousOn_of_continuous
    (show ContinuousOn (pt : ℂ → Sph) (closure (points U)) from
      OnePoint.continuous_coe.continuousOn)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  refine ⟨δ, hδ, fun V hV hn hdiam => ?_⟩
  have hbV := hb.subset hV
  rw [P211.closure_onSphere hbV]
  apply diameter_le_of_pairwise ((hn.mono subset_closure).image pt)
  rintro x ⟨z, hz, rfl⟩ y ⟨w, hw, rfl⟩
  exact (hd z (closure_mono hV hz) w (closure_mono hV hw)
    ((Metric.dist_le_diam_of_mem hbV.closure hz hw).trans_lt hdiam)).le

theorem sweep_holes {J : AuxiliaryField} {W : S10.Wall} {s : Side}
    (hs : IsJordanWindow (sideWindow W s))
    (hg : SweepGood (P211.sideNode J W s))
    (ht : TerminalOff (P211.sideNode J W s))
    (hc : pt '' (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).trace =
      (graphAt J W s).gasket \ {pole})
    (he : ∀ n : ℕ, pt '' drawnHalfLayers (sideWindow W s) (baseMean W s)
      (baseField J W s) n = graphBall (graphAt J W s) n)
    (hm : UniformActiveMesh (sideWindow W s) (baseMean W s) (baseField J W s)) :
    ∀ r > 0, ∃ n : ℕ, ∀ j ≥ n,
      ∀ x ∈ (graphAt J W s).gasket, x ∉ graphBall (graphAt J W s) j →
        ∃ V : Region, IsOpen V ∧ x ∈ V ∧ Disjoint V (graphBall (graphAt J W s) j) ∧
          IsPreconnected (frontier V) ∧ frontier V ⊆ graphBall (graphAt J W s) j ∧
          sDiam (closure V) ≤ r := by
  intro r hr
  obtain ⟨δ, hδ, hd⟩ := spherical_diameter_control hs.2 hr
  obtain ⟨n, hn⟩ := hm δ hδ
  refine ⟨n, fun j hj x hx hxoff => ?_⟩
  obtain ⟨z, hz, rfl⟩ := side_closure_subset_chart hs.2 hx.1
  have hzU : z ∈ points (sideWindow W s) := by
    by_contra h
    have hf : z ∈ frontier (points (sideWindow W s)) :=
      ⟨hz, fun hi => h (interior_subset hi)⟩
    apply hxoff
    apply graphBall_mono _ (Nat.zero_le j)
    rw [← he 0, drawnHalfLayers_zero]
    exact ⟨z, hf, rfl⟩
  have hzF : z ∈ (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).trace := by
    apply P211.pt_mem.mp
    rw [hc]
    exact ⟨hx, OnePoint.coe_ne_infty z⟩
  have hzoff : z ∉ drawnHalfLayers (sideWindow W s) (baseMean W s)
      (baseField J W s) j := fun h => hxoff (he j ▸ mem_image_of_mem pt h)
  obtain ⟨a, ha, hp, hl, hza⟩ := active_of_off_drawn ht hzU hzF j hzoff
  let A := sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a
  have hA := sweep_node_dw hg (P211.dw_of_jordan hs) hp
  have hsub := P214.sweepNode_domain_subset_root (sideWindow W s)
    (baseMean W s) (baseField J W s) a
  refine ⟨onSphere A.domain,
    OnePoint.isOpenEmbedding_coe.isOpenMap _ A.domain.isOpen,
    ⟨z, hza, rfl⟩, ?_, dw_frontier_preconnected hA, ?_,
    hd A.domain hsub ⟨z, hza⟩ (hn j hj a ha hp hl)⟩
  · have hdis := node_disjoint_drawn hg hp
    rw [ha] at hdis
    rw [← he j]
    apply disjoint_left.2
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    exact disjoint_left.mp hdis hu (P211.inj_pt hvu ▸ hv)
  · rw [P211.frontier_onSphere hA.2, ← he j]
    have hf := node_frontier_drawn hg hp
    rw [ha] at hf
    exact image_mono hf

theorem orderedApproximation_of_sweep {J : AuxiliaryField} {W : S10.Wall} {s : Side}
    (hs : IsJordanWindow (sideWindow W s))
    (hg : SweepGood (P211.sideNode J W s))
    (ht : TerminalOff (P211.sideNode J W s))
    (hc : pt '' (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).trace =
      (graphAt J W s).gasket \ {pole})
    (he : ∀ n : ℕ, pt '' drawnHalfLayers (sideWindow W s) (baseMean W s)
      (baseField J W s) n = graphBall (graphAt J W s) n)
    (hl : ∀ j, IsCompact (graphBall (graphAt J W s) j) ∧ ShortConnections (graphAt J W s) j)
    (hm : UniformActiveMesh (sideWindow W s) (baseMean W s) (baseField J W s)) :
    OrderedApproximation (graphAt J W s) :=
  orderedApproximation_of_holes (gasket_avoids_pole hs.2) hl (sweep_holes hs hg ht hc he hm)

end CriticalFK.P215
