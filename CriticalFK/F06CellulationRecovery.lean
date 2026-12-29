import CriticalFK.F06CellulationTransport
import CriticalFK.F06InducedFaces

/-! # Uniformly controlled recovery of a buffered finite cellulation -/

namespace CriticalFK.F06

open Set Function Topology MoT.Top.Moore MoT.Pf.S01_M10

/-- The analytic hypotheses of Lemma 5.15 recover any fixed buffered cellulation.
Every source disk, arc, Jordan side, and matching is constructed in the proof. -/
theorem recover_buffered_cellulation {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y V E F : Type*} [MetricSpace Y] [Finite V] [Finite E] [Finite F] [Nontrivial F]
    (hY : IsTopSphere Y) (hX : ∀ n, IsTopSphere (X n))
    (G : ∀ n, X n → Y) (hG : ∀ n, Continuous (G n))
    (hdense : DenseImages G) (hlift : UniformLifts G)
    {ε : ℝ} (D : BufferedCellulation Y V E F ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : Stage (X n) Y,
      ∀ x y, (x,y) ∈ a.near → dist y (G n x) < ε := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨N₁,hN₁⟩ := target_graph_lifts hY hX G hG hdense hlift D.chart D.chart_open
    D.point_inj D.source D.target D.ends_ne D.edge D.edge_arc D.edge_vertices D.edge_inter
    D.vertexOpen D.vertexOpen_open D.point_mem D.edgeOpen D.edgeOpen_open D.edge_subset
    D.vertex_edge
  choose N₂ hN₂ using fun f => controlled_induced_face (V := V) (E := E) hX G hdense hlift
    (D.outside_compact f) (D.outside_connected f) (D.joining_open f) (D.outside_joining f)
  obtain ⟨N₃,hN₃⟩ := dense_hits_finite_opens G hdense (fun f => interior (D.outside f))
    (fun _ => isOpen_interior) D.outside_interior
  refine ⟨max (max N₁ (Finset.univ.sup N₂)) N₃,fun n hn => ?_⟩
  have hsX := sphereLike_of_isTopSphere (hX n)
  have := hsX.metrizable
  let := TopologicalSpace.metrizableSpaceMetric (X n)
  have := hsX.nontrivial
  obtain ⟨p,R,-,hpO,hR,hv,hRR⟩ := hN₁ n ((le_max_left _ _).trans (le_max_left _ _) |>.trans hn)
  obtain ⟨g,hgc,hgi,hge,-⟩ := match_embedded_networks
    (fun v => D.chart v 0) p D.source D.target D.edge R
    D.edge_arc (fun e => (hR e).1) D.edge_vertices hv D.edge_inter hRR
  have hJ : ∀ f, IsSCC (⋃ e ∈ D.boundary f, R e) := by
    intro f
    rw [← D.image_boundary R g hge]
    exact isSCC_image_on (D.isFace f).2.2 (D.boundary_subset f) hgc hgi
  have hJavoid : ∀ f x, x ∈ (⋃ e ∈ D.boundary f, R e) → G n x ∉ D.joining f := by
    intro f x hx
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.1 hx
    exact fun hU => disjoint_left.1 (D.boundary_avoids f e he) ((hR e).2 hxe) hU
  have hKne : ∀ f, (G n ⁻¹' D.outside f).Nonempty := fun f =>
    (hN₃ n ((le_max_right _ _).trans hn) f).mono (preimage_mono interior_subset)
  have hp : ∀ f v, p v ∈ (⋃ e ∈ D.boundary f, R e) ∨ G n (p v) ∈ D.outside f := by
    intro f v
    by_cases h : D.chart v 0 ∈ frontier (D.face f)
    · exact Or.inl ((D.lifted_vertex_mem p R hv f v).2 h)
    · exact Or.inr (D.vertex_outside f v h (hpO v))
  have hind : ∀ f e, e ∉ D.boundary f →
      p (D.source e) ∉ (⋃ j ∈ D.boundary f, R j) ∨
      p (D.target e) ∉ (⋃ j ∈ D.boundary f, R j) := by
    intro f e he
    simpa only [D.lifted_vertex_mem p R hv] using D.induced f e he
  have hfaces : ∀ f, ∃ W : Set (X n), IsFace W ∧
      frontier W = (⋃ e ∈ D.boundary f, R e) ∧
      Disjoint W (⋃ e, R e) ∧ W ⊆ G n ⁻¹' (D.outside f)ᶜ := by
    intro f
    have hNf : N₂ f ≤ n := (Finset.le_sup (f := N₂) (Finset.mem_univ f)).trans
      ((le_max_right _ _).trans (le_max_left _ _) |>.trans hn)
    exact hN₂ f n hNf p D.source D.target R (D.boundary f) (fun e => (hR e).1)
      hv hRR (hJ f) (hJavoid f) (hKne f) (hp f) (hind f)
  choose W hW hWbd hWoff hWcontrol using hfaces
  obtain ⟨T,m,hTF,hσ⟩ := match_recovered_cellulation hsX D p R (fun e => (hR e).1)
    hv hRR W hW hWbd hWoff
  apply stage_of_indexed_control T D.tiling W D.face hTF m hσ
  intro f x y hx hy
  apply D.control f (G n x) y _ hy
  exact (hG n).closure_preimage_subset _ (closure_mono (hWcontrol f) hx)

end CriticalFK.F06
