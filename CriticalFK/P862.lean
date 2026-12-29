import CriticalFK.P614Plan
import CriticalFK.P25JoFin
import CriticalFK.P38CellTransfer

/-! P862: the change of law for the regular boundaries of the cells (`P614.Gap3`). A final cell of the
independent tree has compact closure in the half-plane, so the chart of the domain carries its boundary to the
boundary of the cell of the layer; the coupling of tree and field then gives the layer of the field. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)

namespace CriticalFK.P862
attribute [-instance] IGBlueprint.curveTopology
open S10 P25

/-- The boundary in the plane of a set of the sphere. -/
theorem pre_frontier (B : Set Sph) : pt ⁻¹' frontier B = frontier (pt ⁻¹' B) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
    OnePoint.continuous_coe B

theorem pre_image (B : Set ℂ) : pt ⁻¹' (pt '' B) = B :=
  preimage_image_eq B OnePoint.coe_injective

/-- The closure of a cell which does not touch the boundary is a compact set of the half-plane. -/
theorem compact_closure {g : SphereMap} (hg : Gd g) (hcl : MapsTo g (closure half) half) :
    IsCompact (closure (V g)) ∧ closure (V g) ⊆ H := by
  have hK : IsCompact (g '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hg.cont
  have hKH : g '' closure half ⊆ pt '' H := hcl.image_subset
  have hc : IsCompact (pt ⁻¹' (g '' closure half)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK
      (hKH.trans (image_subset_range _ _))
  have hV : V g ⊆ pt ⁻¹' (g '' closure half) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨pt z, subset_closure ⟨z, hz, rfl⟩, (hg.coe hz).2⟩
  have hs := closure_minimal hV hc.isClosed
  refine ⟨hc.of_isClosed_subset isClosed_closure hs, fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := hKH (hs hz)
  exact OnePoint.coe_injective e ▸ hw

/-- A chart carries the boundary of a relatively compact open set to the boundary of its image. -/
theorem frontier_image {φ : ℂ → ℂ} {O A : Set ℂ} (hd : DifferentiableOn ℂ φ O)
    (hi : InjOn φ O) (hA : IsOpen A) (hc : IsCompact (closure A)) (hs : closure A ⊆ O) :
    frontier (φ '' A) = φ '' frontier A := by
  have hAO : A ⊆ O := subset_closure.trans hs
  have ho : IsOpen (φ '' A) := Disc.isOpen_image hA (hd.mono hAO) (hi.mono hAO)
  have hcl : closure (φ '' A) = φ '' closure A :=
    Subset.antisymm (closure_minimal (image_mono subset_closure)
      (hc.image_of_continuousOn (hd.continuousOn.mono hs)).isClosed)
      (hd.continuousOn.mono hs).image_closure
  rw [ho.frontier_eq, hA.frontier_eq, hcl, (hi.mono hs).image_sdiff_subset subset_closure]

/-- The regular boundary of a cell of the tree stays regular in the domain. -/
theorem regular_cell {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) {g : SphereMap} (hg : Gd g)
    (hcl : MapsTo g (closure half) half) (hr : P614.Regular (pt ⁻¹' frontier (g '' half))) :
    P614.Regular (pt ⁻¹' frontier (pt '' (φ '' V g))) := by
  obtain ⟨hc, hs⟩ := compact_closure hg hcl
  rw [hg.pt_V, pre_frontier, pre_image] at hr
  rw [pre_frontier, pre_image, frontier_image hφ.1 hφ.2.injOn hg.V_open hc hs]
  exact hr.image_compact (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    QuantumZipper.isOpen_H (frontier_subset_closure.trans hs) hφ.1 hφ.2.injOn

/-- **The change of law.** -/
theorem Gap3_of : P614.Gap3 := by
  intro hreg U hU c
  obtain ⟨φ, hφ⟩ := exists_chart hU
  obtain ⟨F0, hF0⟩ := exists_twoValuedMap U hU 0 p4.a p4.b p4.ha p4.hb p4.hab
  have hF : TwoValuedMap U c p4.a p4.b (P38.rootLayer U c) :=
    P38.rootLayer_map P201.U6_1a_new.1 hU c
  have hP := (T0_ok p4).prob
  have h1 : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (P38.rootLayer U c h) n →
      P614.Regular (pt ⁻¹' frontier (onSphere (cell U (P38.rootLayer U c h) n))) := by
    refine Rgn.transfer hφ hU (T0_rgn p4) p4.ha p4.hb p4.hab c hF
      (p := fun A => ∀ n, CellIndex U A n →
        P614.Regular (pt ⁻¹' frontier (onSphere (cell U A n))))
      (fun A A' hA _ h n hn => ?_) ?_
    · have := h n ((cell_congr hA n).1.2 hn)
      rwa [(cell_congr hA n).2] at this
    · filter_upwards [no_touch hφ hU hF0, hreg] with ω hω hr n hn
      obtain ⟨ν, hν, e, -⟩ := layer_cell hφ (T0_ok p4) _ ω c hn
      show P614.Regular (pt ⁻¹' frontier (pt '' points _))
      rw [e]
      exact regular_cell hφ ((T0_ok p4).gd ν ω) (hω ν hν) (hr ν hν)
  filter_upwards [P25.jordan U hU c _ hF, h1] with h a b n hn using ⟨a n hn, b n hn⟩

#print axioms Gap3_of

end CriticalFK.P862
