import CriticalFK.F01GridGluing
import CriticalFK.F01GridGeometry

/-! Every compact topological rectangle on a complex sphere is contained in
one analytic chart. A Lebesgue number makes the initial grid cells local. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem chart_lebesgue_number (T : X ≃ₜ Sph) {K : Set ℂ} (hK : IsCompact K) :
    ∃ δ > 0, ∀ z ∈ K, ∃ c : OpenPartialHomeomorph X ℂ,
      A.IsHolomorphicChart c ∧ diskParameter T '' ball z δ ⊆ c.source := by
  have hex : ∀ z : ℂ, ∃ c : OpenPartialHomeomorph X ℂ,
      c ∈ A.charts ∧ diskParameter T z ∈ c.source := fun z => A.cover (diskParameter T z)
  choose c hc hx using hex
  let U (z : ℂ) := diskParameter T ⁻¹' (c z).source
  have hU (z : ℂ) : IsOpen (U z) := (c z).open_source.preimage (diskParameter_continuous T)
  have hcov : K ⊆ ⋃ z, U z := fun z _ => mem_iUnion.mpr ⟨z, hx z⟩
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric hK hU hcov
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  obtain ⟨w, hw⟩ := hcover z hz
  refine ⟨c w, A.chart_mem_holomorphic (hc w), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hw hu

theorem rectangle_chart_neighborhood (T : X ≃ₜ Sph) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    A.HasChartNeighborhood (diskParameter T '' closedRect a b c d) := by
  obtain ⟨δ, hδ, hlocal⟩ := A.chart_lebesgue_number T (closedRect_compact a b c d)
  obtain ⟨n, hn, hsize⟩ := exists_grid_size (a := a) (b := b) (c := c) (d := d) hδ
  let x := gridPoint a b n
  let y := gridPoint c d n
  have hx : StrictMono x := gridPoint_strictMono hab hn
  have hy : StrictMono y := gridPoint_strictMono hcd hn
  have hcell : ∀ i < n, ∀ j < n, A.HasChartNeighborhood
      (diskParameter T '' closedRect (x i) (x (i + 1)) (y j) (y (j + 1))) := by
    intro i hi j hj
    have hxi := gridPoint_mem hab hn hi.le
    have hyj := gridPoint_mem hcd hn hj.le
    have hcorner : (⟨x i, y j⟩ : ℂ) ∈ closedRect a b c d :=
      ⟨hxi.1, hxi.2, hyj.1, hyj.2⟩
    obtain ⟨e, he, hsub⟩ := hlocal _ hcorner
    have hdiam : (x (i + 1) - x i) + (y (j + 1) - y j) < δ := by
      change (gridPoint a b n (i + 1) - gridPoint a b n i) +
        (gridPoint c d n (j + 1) - gridPoint c d n j) < δ
      rwa [gridPoint_step, gridPoint_step]
    exact ⟨e, he, (image_mono (closedRect_subset_ball_corner hdiam)).trans hsub⟩
  have h := A.join_chart_grid T x y hx hy hn hn hcell
  simpa only [x, y, gridPoint_zero, gridPoint_end a b hn, gridPoint_end c d hn] using h

end CriticalFK.F01.ComplexAtlas
