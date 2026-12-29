import CriticalFK.P215Drawn
import CriticalFK.P215SweepTransfer
import CriticalFK.P215MeshTransfer
import CriticalFK.P209Main
import CriticalFK.P201Main

/-! Reachability requires only the forward inclusion and shrinking cells. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem sweep_holes_forward {J : AuxiliaryField} {W : S10.Wall} {s : Side}
    (hs : IsJordanWindow (sideWindow W s))
    (hg : SweepGood (P211.sideNode J W s)) (ht : TerminalOff (P211.sideNode J W s))
    (hc : pt '' (P211.FF (P211.sideNode J W s)).trace = (graphAt J W s).gasket \ {pole})
    (he : ∀ j, pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) j ⊆
      graphBall (graphAt J W s) j)
    (hm : UniformActiveMesh (sideWindow W s) (baseMean W s) (baseField J W s)) :
    ∀ r > 0, ∃ j : ℕ, ∀ x ∈ (graphAt J W s).gasket, x ∉ graphBall (graphAt J W s) j →
      ∃ V : Region, IsOpen V ∧ x ∈ V ∧ frontier V ⊆ graphBall (graphAt J W s) j ∧
        sDiam (closure V) ≤ r := by
  intro r hr
  obtain ⟨δ, hδ, hd⟩ := spherical_diameter_control hs.2 hr
  obtain ⟨j, hj⟩ := hm δ hδ
  refine ⟨j, fun x hx hxoff => ?_⟩
  obtain ⟨z, hz, rfl⟩ := side_closure_subset_chart hs.2 hx.1
  have hzU : z ∈ points (sideWindow W s) := by
    by_contra h
    apply hxoff
    apply graphBall_mono _ (Nat.zero_le j)
    apply he 0
    rw [drawnHalfLayers_zero]
    exact ⟨z, ⟨hz, fun hi => h (interior_subset hi)⟩, rfl⟩
  have hzF : z ∈ (P211.FF (P211.sideNode J W s)).trace := by
    apply P211.pt_mem.mp
    rw [hc]
    exact ⟨hx, OnePoint.coe_ne_infty z⟩
  obtain ⟨a, ha, hp, hl, hza⟩ := active_of_off_drawn ht hzU hzF j
    (fun h => hxoff (he j ⟨z, h, rfl⟩))
  let A := sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a
  have hsub := P214.sweepNode_domain_subset_root (sideWindow W s)
    (baseMean W s) (baseField J W s) a
  refine ⟨onSphere A.domain,
    OnePoint.isOpenEmbedding_coe.isOpenMap _ A.domain.isOpen, ⟨z, hza, rfl⟩, ?_,
    hd A.domain hsub ⟨z, hza⟩ (hj j le_rfl a ha hp hl)⟩
  rw [P211.frontier_onSphere (hs.2.subset hsub)]
  have hf := node_frontier_drawn hg hp
  rw [ha] at hf
  exact (image_mono hf).trans (he j)

theorem sweep_reachable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
    (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
    (ht : TerminalOff (P211.sideNode J W s))
    (hm : UniformActiveMesh (sideWindow W s) (baseMean W s) (baseField J W s))
    {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
    {b : Bool}
    (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace) :
    ∀ L, (graphAt J W s).vertex L → graphDistance (graphAt J W s) L < ⊤ := by
  have hg : SweepGood (P211.sideNode J W s) := by
    unfold SweepGood
    intro a
    dsimp only
    intro hp hl
    exact (C.nice false W hW s hs a hp hl).two.A
  have hh := sweep_holes_forward hs hg ht (C.car false W hW s)
    (sweep_drawn_subset C hW hs hP hA) hm
  have hreg := graph_regular_of_valid (G := graphAt J W s) hW (C.val false) (C.val true)
  intro L hL
  rcases hL with rfl | ⟨V, hV, rfl⟩ | ⟨V, hV, rfl, hsub, hi⟩
  · rw [graphDistance_base]; exact ENat.natCast_lt_top 0
  · have hv : (graphAt J W s).vertex V.loop := Or.inr (Or.inl ⟨V, hV, rfl⟩)
    exact reachable_of_small_holes hv (hreg.1 _ hv) (P202.trace_sub_sideCarpet (C.val false) hV) hh
  · have hv : (graphAt J W s).vertex V.loop := Or.inr (Or.inr ⟨V, hV, rfl, hsub, hi⟩)
    exact reachable_of_small_holes hv (hreg.1 _ hv) hsub hh

/-- Forward inclusion and finiteness, with every transfer dependency explicit. -/
theorem L6_9_forward_reachable_of (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.P6_1)
    (h3 : CriticalFK.S10.L6_5) (h4 : CriticalFK.S10.L6_8) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) →
      (∀ j, pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) j ⊆
        graphBall (graphAt J W s) j) ∧
      ∀ L, (graphAt J W s).vertex L → graphDistance (graphAt J W s) L < ⊤ := by
  have hcomp := P201.U6_2a_of h1
  have hterm := wall_sweep_geometry_of h1 h2 (P211.D6_6_kernel_of h1 hcomp)
  filter_upwards [P211.ae_ctx h1 hcomp h3 h2, P209.U6_2b_of h1 h2,
    hterm, wall_uniform_mesh_of h1 h2 h4] with J C hpar ht hm W hW s hs
  obtain ⟨P, r, hP⟩ := (hpar W hW s).1
  obtain ⟨σ, hσ, hlev, hA⟩ := (hpar W hW s).2 P r hP
  obtain ⟨b, rfl⟩ : ∃ b, P211.sg b = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  exact ⟨sweep_drawn_subset C hW hs hP hA,
    sweep_reachable C hW hs (ht W hW s hs).2 (hm W hW s hs) hP hA⟩

end CriticalFK.P215
