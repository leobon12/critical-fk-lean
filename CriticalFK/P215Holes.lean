import CriticalFK.P215ApproximationMesh

/-! Small open holes with connected reached boundaries supply the exact
excursion certificate used by the ordered approximation argument. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

/-- The interior of an excursion cannot cross a reached boundary. -/
theorem excursion_in_hole {G : WallGraph} {j : ℕ} {a : Curve} {U : Region}
    (ho : IsOpen U) (hf : frontier U ⊆ graphBall G j)
    {s t : ℝ} (hst : s < t)
    (hoff : ∀ u ∈ Ioo s t, a.run u ∉ graphBall G j)
    (hmeet : (a.run '' Ioo s t ∩ U).Nonempty) :
    a.run '' Icc s t ⊆ closure U := by
  have hi : a.run '' Ioo s t ⊆ U :=
    MoT.Pf.S01_M4.subset_of_disjoint_frontier ho
      (isPreconnected_Ioo.image a.run (N17_2Window.continuous_run a).continuousOn)
      (disjoint_left.2 fun _ ⟨u, hu, he⟩ hz => hoff u hu (he ▸ hf hz)) hmeet
  rw [← closure_Ioo hst.ne]
  exact (image_closure_subset_closure_image (N17_2Window.continuous_run a)).trans
    (closure_mono hi)

/-- Pointwise coverage off a graph ball is enough; no choice of a hole has
to be measurable, and no locally finite enumeration of holes is assumed. -/
theorem excursionMesh_of_holes {G : WallGraph} {j : ℕ} {a : Curve} {r : ℝ}
    (ha : a.trace ⊆ G.gasket)
    (hh : ∀ x ∈ G.gasket, x ∉ graphBall G j → ∃ U : Region,
      IsOpen U ∧ x ∈ U ∧ Disjoint U (graphBall G j) ∧
      IsPreconnected (frontier U) ∧ frontier U ⊆ graphBall G j ∧
      sDiam (closure U) ≤ r) : ExcursionMesh G j a r := by
  intro s t hs hst ht hsa hta hoff
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have hu : a.run u ∈ a.trace :=
    ⟨u, ⟨hs.trans hsu.le, hut.le.trans ht⟩, rfl⟩
  obtain ⟨U, ho, huU, hdis, hconn, hfr, hdiam⟩ :=
    hh (a.run u) (ha hu) (hoff u ⟨hsu, hut⟩)
  have hcl := excursion_in_hole ho hfr hst hoff ⟨a.run u, ⟨u, ⟨hsu, hut⟩, rfl⟩, huU⟩
  have hend : ∀ v, v ∈ Icc s t → a.run v ∈ graphBall G j → a.run v ∈ frontier U := by
    intro v hv hvB
    rw [ho.frontier_eq]
    exact ⟨hcl ⟨v, hv, rfl⟩, fun hvU => disjoint_left.mp hdis hvU hvB⟩
  refine ⟨frontier U, hconn, hfr, hend s ⟨le_rfl, hst.le⟩ hsa,
    hend t ⟨hst.le, le_rfl⟩ hta, ?_⟩
  have hsub : frontier U ∪ a.run '' Icc s t ⊆ closure U :=
    union_subset frontier_subset_closure hcl
  apply diameter_le_of_pairwise ⟨a.run s, Or.inr ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩⟩
  intro x hx y hy
  exact (sdist_le_diameter (hsub hx) (hsub hy)).trans hdiam

/-- An abstract active-hole criterion for the full conclusion, including
ordered traversal, every prescribed open neighborhood, and protected winding. -/
theorem orderedApproximation_of_holes {G : WallGraph}
    (hp : pole ∉ G.gasket)
    (hl : ∀ j, IsCompact (graphBall G j) ∧ ShortConnections G j)
    (hh : ∀ r > 0, ∃ n : ℕ, ∀ j ≥ n,
      ∀ x ∈ G.gasket, x ∉ graphBall G j → ∃ U : Region,
        IsOpen U ∧ x ∈ U ∧ Disjoint U (graphBall G j) ∧
        IsPreconnected (frontier U) ∧ frontier U ⊆ graphBall G j ∧
        sDiam (closure U) ≤ r) : OrderedApproximation G := by
  apply orderedApproximation_of_excursionMeshes hp hl
  rintro a ha ⟨k, hks, hkf⟩ r hr
  obtain ⟨n, hn⟩ := hh r hr
  exact ⟨max k n, graphBall_mono G (le_max_left _ _) hks,
    graphBall_mono G (le_max_left _ _) hkf,
    excursionMesh_of_holes ha (hn _ (le_max_right _ _))⟩

end CriticalFK.P215
