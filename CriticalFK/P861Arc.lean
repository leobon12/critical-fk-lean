import CriticalFK.P614Plan
import CriticalFK.P25JoFin

/-! P861: near a finite boundary point the image of the boundary of the half-plane under a chart
into the open half-plane is a single arc; counting on a splitting line. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open IGBlueprint.Lib

namespace CriticalFK.P861
open P25

/-- The boundary of a cell is the image of the boundary of the half-plane. -/
theorem frontier_cell {f : SphereMap} (hf : Gd f) :
    frontier (f '' half) = f '' (closure half \ half) := by
  have ho : IsOpen (f '' half) := by
    rw [hf.pt_V]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hf.V_open
  rw [ho.frontier_eq, hf.closure_image subset_closure]
  exact (hf.inj.image_sdiff_subset subset_closure).symm

/-- **One arc** near a finite boundary point, inside any neighbourhood of the point. -/
theorem arc_at {f : SphereMap} (hf : Gd f) (hin : MapsTo f (closure half) half) {u : ℝ}
    {W : Set Sph} (hW : IsOpen W) (hu : realPt u ∈ W) :
    ∃ O : Set ℂ, IsOpen O ∧ value (f (realPt u)) ∈ O ∧
      S45.Arcs O (IGBlueprint.pt ⁻¹' (f '' (closure half \ half))) ∧
      IGBlueprint.pt ⁻¹' (f '' (closure half \ half)) ∩ O ⊆
        IGBlueprint.pt ⁻¹' (f '' (W ∩ (closure half \ half))) := by
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hrb : ∀ x : ℝ, realPt x ∈ closure half \ half := N4_5B.realPt_mem_frontier
  have hoH : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
  have hB : IsCompact (closure half \ half) := (isClosed_closure.sdiff hoH).isCompact
  have hfB : ContinuousOn f (closure half \ half) := hf.cont.mono sdiff_subset
  set J : Set ℂ := IGBlueprint.pt ⁻¹' (f '' (closure half \ half)) with hJ
  have hJc : IsClosed J := (hB.image_of_continuousOn hfB).isClosed.preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hW.preimage hrc) u hu
  obtain ⟨e, he, her⟩ := P296.exists_line u hδ
  have hem : ∀ s, e s ∈ ball u δ := fun s => her ▸ mem_range_self s
  -- the curve in finite coordinates
  have hv : ∀ x : ℝ, IGBlueprint.pt (value (f (realPt x))) = f (realPt x) := fun x => by
    obtain ⟨w, -, h⟩ := hin (hrb x).1
    rw [← h]; rfl
  have hφc : Continuous fun x : ℝ => f (realPt x) :=
    hf.cont.comp_continuous hrc fun x => (hrb x).1
  have hφi : Function.Injective fun x : ℝ => f (realPt x) := fun x y h =>
    CriticalFK.P431.realPt_inj (hf.inj (hrb x).1 (hrb y).1 h)
  -- the rest of the boundary
  let B : Set Sph := IGBlueprint.pt '' ball (u : ℂ) δ
  have hBo : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hBr : ∀ x : ℝ, realPt x ∈ B ↔ x ∈ ball u δ := fun x => by
    have hd : dist (x : ℂ) (u : ℂ) = dist x u := Complex.isometry_ofReal.dist_eq x u
    constructor
    · rintro ⟨w, hw, h⟩
      obtain rfl : w = (x : ℂ) := OnePoint.coe_injective h
      rw [mem_ball, ← hd]; exact hw
    · intro hx
      exact ⟨x, by rw [mem_ball, hd]; exact hx, rfl⟩
  have hBb : ∀ z ∈ B ∩ (closure half \ half), ∃ x ∈ ball u δ, z = realPt x := by
    rintro z ⟨hz, hzb⟩
    have h1 : ∃ x : ℝ, z = realPt x := by
      obtain ⟨w, -, rfl⟩ := hz
      rcases (cl_cases .left hzb.1).resolve_left hzb.2 with h | h | ⟨x, -, h⟩ | ⟨x, -, h⟩
      · exact (OnePoint.coe_ne_infty w h).elim
      · exact ⟨0, h.trans (congrArg IGBlueprint.pt (by simp))⟩
      · exact ⟨x, h⟩
      · exact ⟨x, h⟩
    obtain ⟨x, rfl⟩ := h1
    exact ⟨x, (hBr x).1 hz, rfl⟩
  let K : Set Sph := (closure half \ half) \ B
  have hKc : IsClosed (f '' K) :=
    ((hB.diff hBo).image_of_continuousOn (hfB.mono sdiff_subset)).isClosed
  let O : Set ℂ := (IGBlueprint.pt ⁻¹' (f '' K))ᶜ
  have hO : IsOpen O := (hKc.preimage OnePoint.continuous_coe).isOpen_compl
  have hmemO : ∀ x ∈ ball u δ, value (f (realPt x)) ∈ O := by
    rintro x hx ⟨z, hz, h⟩
    have h1 : z = realPt x := hf.inj hz.1.1 (hrb x).1 (h.trans (hv x))
    exact hz.2 (h1 ▸ (hBr x).2 hx)
  have hJO : ∀ y ∈ J ∩ O, ∃ x ∈ ball u δ, f (realPt x) = IGBlueprint.pt y := by
    rintro y ⟨⟨z, hz, h⟩, hy⟩
    have hzB : z ∈ B := by
      by_contra hn; exact hy ⟨z, ⟨hz, hn⟩, h⟩
    obtain ⟨x, hx, rfl⟩ := hBb z ⟨hzB, hz⟩
    exact ⟨x, hx, h⟩
  refine ⟨O, hO, hmemO u (mem_ball_self hδ), ⟨hO.sdiff hJc, fun y hy => ?_⟩, ?_⟩
  · refine ⟨O, Subset.rfl, hO, hy.2, fun s => value (f (realPt (e s))), ?_, ?_⟩
    · refine (P296.isEmbedding_pt.of_comp_iff).1 ?_
      have h1 : IGBlueprint.pt ∘ (fun s => value (f (realPt (e s)))) =
          (fun x : closedBall u δ => f (realPt x)) ∘
            fun s => ⟨e s, ball_subset_closedBall (hem s)⟩ := funext fun s => hv (e s)
      rw [h1]
      have h2 : IsEmbedding fun x : closedBall u δ => f (realPt x) :=
        ((hφc.comp continuous_subtype_val).isClosedEmbedding
          (hφi.comp Subtype.val_injective)).isEmbedding
      exact h2.comp (IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtype_val
        he.isEmbedding)
    · ext z
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨⟨_, hrb (e s), (hv (e s)).symm⟩, hmemO _ (hem s)⟩
      · intro hz
        obtain ⟨x, hx, h⟩ := hJO z hz
        obtain ⟨s, rfl⟩ : x ∈ range e := her ▸ hx
        exact ⟨s, OnePoint.coe_injective ((hv (e s)).trans h)⟩
  · intro y hy
    obtain ⟨x, hx, h⟩ := hJO y hy
    exact ⟨_, ⟨hb hx, hrb x⟩, h⟩

/-- **Counting on a splitting line**, at every point of the open half-plane off a countable set. -/
theorem count_at {ω : Om} {κ : Nd} (hκ : κ ∈ Typed.Nf p4 (ty0 p4)) (he : ω ∈ (T0 p4).ex κ)
    (hc : P614.ContactCounts ω) (hm : P302.Mild H (ω κ).finiteTrace)
    (hcl : (ω κ).trace ⊆ closure half) :
    ∃ e : Set ℂ, e.Countable ∧ ∀ x ∈ (P614.treeLine ω κ ∩ H) \ e,
      ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ P302.Count U (P614.treeLine ω κ) := by
  obtain ⟨e, hec, hcn⟩ := hc κ hκ he
  have hg := (T0_ok p4).gd κ ω
  refine ⟨e, hec, ?_⟩
  rintro x ⟨⟨⟨z, hz, hzx⟩, hxH⟩, hxe⟩
  by_cases hzh : z ∈ half
  · obtain ⟨w, hw, rfl⟩ := hzh
    have hwx : localCoord ((T0 p4).ch κ ω) w = x :=
      OnePoint.coe_injective ((hg.coe hw).2.symm.trans hzx)
    refine ⟨V ((T0 p4).ch κ ω), hg.V_open, ⟨w, hw, hwx⟩, ?_⟩
    refine (hm.count.image QuantumZipper.isOpen_H hg.diff hg.injOn).mono subset_rfl ?_
    rintro y ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩
    have hab : a = IGBlueprint.pt b := hg.inj (hcl ha) (subset_closure ⟨b, hb, rfl⟩)
      (hay.trans (by rw [(hg.coe hb).2, hby]))
    exact ⟨b, ⟨show IGBlueprint.pt b ∈ (ω κ).trace from hab ▸ ha, hb⟩, hby⟩
  · obtain ⟨U, hU, hxU, -, h⟩ := hcn x ⟨⟨hxH, z, ⟨hz, hzh⟩, hzx⟩, hxe⟩
    exact ⟨U, hU, hxU, h⟩

end CriticalFK.P861
