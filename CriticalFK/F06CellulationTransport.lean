import CriticalFK.F06CellulationData
import CriticalFK.F06RecoveredTiling
import CriticalFK.F06SharedBoundary

/-! # Transporting the local incidence of a cellulation to its recovered faces -/

namespace CriticalFK.F06

open Set Function Topology MoT.Top.Moore MoT.Pf.S01_M4 MoT.Pf.S01_M10

theorem match_recovered_cellulation {X Y V E F : Type*}
    [TopologicalSpace X] [MetricSpace Y] [Finite V] [Finite E] [Finite F] [Nontrivial F]
    (hX : SphereLike X) {ε : ℝ} (D : BufferedCellulation Y V E F ε)
    (p : V → X) (R : E → Set X)
    (hR : ∀ e, IsArc (R e) (p (D.source e)) (p (D.target e)))
    (hv : ∀ e v, p v ∈ R e ↔ v = D.source e ∨ v = D.target e)
    (hRR : ∀ e f, e ≠ f → R e ∩ R f ⊆ range p)
    (W : F → Set X) (hW : ∀ f, IsFace (W f))
    (hWbd : ∀ f, frontier (W f) = ⋃ e ∈ D.boundary f, R e)
    (hWoff : ∀ f, Disjoint (W f) (⋃ e, R e)) :
    ∃ T : Tiling X, ∃ m : Match T D.tiling,
      T.faces = range W ∧ ∀ f, m.σ (W f) = D.face f := by
  have := hX.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  have := hX.nontrivial
  have hYne : Nonempty Y := by
    obtain ⟨f⟩ : Nonempty F := inferInstance
    exact (D.isFace f).2.1.nonempty.to_subtype |>.map Subtype.val
  obtain ⟨g,hgc,hgi,hge,hgp⟩ := match_embedded_networks
    (fun v => D.chart v 0) p D.source D.target D.edge R
    D.edge_arc hR D.edge_vertices hv D.edge_inter hRR
  obtain ⟨k,hkc,hki,hke,-⟩ := match_embedded_networks
    p (fun v => D.chart v 0) D.source D.target R D.edge
    hR D.edge_arc hv D.edge_vertices hRR D.edge_inter
  have hgb : ∀ f, g '' frontier (D.face f) = frontier (W f) := by
    intro f
    rw [D.image_boundary R g hge, hWbd]
  have hkb : ∀ f, k '' frontier (W f) = frontier (D.face f) := by
    intro f
    rw [hWbd, D.frontier_eq]
    simp only [image_iUnion, hke]
  have hWi : Injective W := by
    intro f j hfj
    apply D.boundary_inj
    change frontier (D.face f) = frontier (D.face j)
    rw [← hkb f, ← hkb j, hfj]
  have hbd : ∀ f, frontier (W f) ⊆ ⋃ e, R e := by
    intro f
    rw [hWbd]
    exact iUnion₂_subset fun e _ => subset_iUnion _ e
  have hfix : ∀ v, D.chart v 0 ∈ (⋃ e, D.edge e) → g (D.chart v 0) = p v := by
    intro v hv'
    obtain ⟨e,he⟩ := mem_iUnion.1 hv'
    exact hgp e v he
  have hlocal : (⋃ e, R e) \ range p ⊆ interior (⋃ f, closure (W f)) := by
    rintro x ⟨hx,hxp⟩
    obtain ⟨e,hxe⟩ := mem_iUnion.1 hx
    obtain ⟨f,j,v,w,hC,heC⟩ := D.shared e
    let C := frontier (D.face f) ∩ frontier (D.face j)
    have hCΓ : C ⊆ ⋃ e, D.edge e := inter_subset_left.trans (D.boundary_subset f)
    have hC' : IsArc (g '' C) (p v) (p w) := by
      have hh := isArc_image_on hC hCΓ hgc hgi
      rw [hfix v (hCΓ (ends_mem_of_isArc hC).1),
        hfix w (hCΓ (ends_mem_of_isArc hC).2)] at hh
      exact hh
    have hinter : frontier (W f) ∩ frontier (W j) = g '' C := by
      rw [image_inter_of_injOn hgi (D.boundary_subset f) (D.boundary_subset j), hgb, hgb]
    have hcov := faces_cover_shared_arc hX (hW f) (hW j) hC' hinter
      ((hWoff f).mono_right (hbd j)) ((hWoff j).mono_right (hbd f))
    have hxC : x ∈ g '' C := by
      rw [← hge e] at hxe
      exact image_mono heC hxe
    have hxends : x ∉ ({p v,p w} : Set X) := by
      rintro (rfl | rfl) <;> exact hxp (mem_range_self _)
    exact interior_mono (union_subset (subset_iUnion _ f) (subset_iUnion _ j))
      (hcov ⟨hxC,hxends⟩)
  obtain ⟨T,hTF⟩ := tiling_of_recovered_faces hX W hW hWi (finite_range p) hbd hWoff hlocal
  obtain ⟨m,-,hσ⟩ := match_indexed_faces T D.tiling W D.face hWi D.face_inj hTF D.faces
    R D.edge D.boundary hWbd D.frontier_eq k hkc hki hke
  exact ⟨T,m,hTF,hσ⟩

end CriticalFK.F06
