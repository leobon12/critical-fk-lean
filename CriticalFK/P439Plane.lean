import CriticalFK.S41StatementsWeld
import CriticalFK.P439Way
import CriticalFK.P439Field

/-! P439, part 10: the pasted map in the plane: a homeomorphism off the holes, conformal (the chords are removable as a pair), which carries the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S12E1 MoT.S12E2
open CriticalFK.S41 (PairRem closedH)
open scoped Classical

namespace CriticalFK.P439

variable {x y : Weld} {φ φ' : SphereMap} {ι : Type} {P Q : ι → Piece} {E E' : ι → Set Sph} {g g' : ι → SphereMap} {i₀ : ι}

/-- The points of the closed half-plane off the image of the hole. -/
def offHole (p : Piece) (A : Set Sph) : Set ℂ := {z | pt z ∈ closure half \ p.F '' A}

/-- The pasted map in the plane. -/
def psiC (x : Weld) (φ : SphereMap) (P Q : ι → Piece) (g : ι → SphereMap) : ℂ → ℂ := localCoord (psi x φ P Q g)

theorem pt_value {z : Sph} (hz : z ≠ pole) : pt (value z) = z := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hz
  | coe z => rfl

namespace Way

/-- The chart of a piece in the plane. -/
theorem chart_plane (W : Way x y φ φ' P Q E E' g g' i₀) (i : ι) : (∀ w ∈ H, (P i).F (pt w) = pt (localCoord (P i).F w)) ∧
    Conf (localCoord (P i).F) hWin hWin := by
  obtain ⟨s, hs⟩ := W.piece i
  obtain ⟨_, _, c⟩ := W.chart i
  obtain ⟨l, d, b⟩ := S13C0.chart_fin c fun h => pole_not_half (piece_sub hs h).1
  exact ⟨l, d, b.injOn, fun z hz => S13C0.pt_mem.1 (piece_sub hs (b.mapsTo hz)).1⟩

theorem not_in_hole (W : Way x y φ φ' P Q E E' g g' i₀) (hE : E i₀ ⊆ closure half) {i : ι} {w : Sph} (hw : w ∈ half) (hn : w ∉ E i) :
    (P i).F w ∉ (P i₀).F '' E i₀ := by
  rintro ⟨w', hw', e⟩
  by_cases hh : w' ∈ half
  · obtain rfl := W.uniq (W.in_half i₀ hh) (e ▸ W.in_half i hw)
    obtain ⟨_, _, c⟩ := W.chart i₀
    exact hn (c.1.1.2.2.1.injOn hh hw e ▸ hw')
  · exact W.off i (W.in_half i hw) (e ▸ W.on_arcs i₀ (hE hw') hh)

section
variable (W : Way x y φ φ' P Q E E' g g' i₀) (W' : Way y x φ' φ Q P E' E g' g i₀)
include W W'

theorem psiC_pt {z : ℂ} (hz : z ∈ offHole (P i₀) (E i₀)) : pt (psiC x φ P Q g z) = psi x φ P Q g (pt z) := by
  refine pt_value fun h => OnePoint.coe_ne_infty z ?_
  have h1 := W.psi_left W' hz.1 hz.2
  rw [show psi x φ P Q g (pt z) = pole from h, W'.psi_top] at h1
  exact h1.symm

theorem psiC_maps : MapsTo (psiC x φ P Q g) (offHole (P i₀) (E i₀)) (offHole (Q i₀) (E' i₀)) := fun z hz => by
  have h := W.psi_maps hz
  rw [← W.psiC_pt W' hz] at h; exact h

theorem psiC_left : LeftInvOn (psiC y φ' Q P g') (psiC x φ P Q g) (offHole (P i₀) (E i₀)) := fun z hz => by
  refine OnePoint.coe_injective ?_
  show pt _ = pt z
  rw [W'.psiC_pt W (W.psiC_maps W' hz), W.psiC_pt W' hz, W.psi_left W' hz.1 hz.2]

theorem psiC_bij : BijOn (psiC x φ P Q g) (offHole (P i₀) (E i₀)) (offHole (Q i₀) (E' i₀)) :=
  ⟨W.psiC_maps W', (W.psiC_left W').injOn, fun z hz => ⟨_, W'.psiC_maps W hz, W'.psiC_left W hz⟩⟩

theorem psiC_cont (hE : E i₀ ⊆ closure half) : ContinuousOn (psiC x φ P Q g) (offHole (P i₀) (E i₀)) := by
  refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
  exact ((W.psi_cont hE).comp (f := pt) OnePoint.continuous_coe.continuousOn fun z hz => hz).congr fun z hz => W.psiC_pt W' hz

theorem psiC_half : MapsTo (psiC x φ P Q g) (H ∩ offHole (P i₀) (E i₀)) H := fun _ hz => by
  refine S13C0.pt_mem.1 ?_
  rw [W.psiC_pt W' hz.2]; exact W.psi_half (S13C0.pt_mem.2 hz.1) hz.2.2

theorem psiC_trace {z : ℂ} (hz : z ∈ offHole (P i₀) (E i₀)) (ht : z ∈ x.c.finiteTrace) : psiC x φ P Q g z ∈ y.c.finiteTrace := by
  show pt _ ∈ y.c.trace
  rw [W.psiC_pt W' hz, psi_arcs (Or.inl ht)]; exact W.chord ht

/-- The part of the chart of a piece which is compared. -/
def dom (E : ι → Set Sph) (i : ι) : Window := win (H \ pt ⁻¹' E i)

omit W' in
theorem dom_points (i : ι) : points (dom E i) = H \ pt ⁻¹' E i :=
  (QuantumZipper.isOpen_H.sdiff ((W.closed i).preimage OnePoint.continuous_coe)).interior_eq

omit W W' in
theorem dom_le (i : ι) : dom E i ≤ hWin := fun _ hz => (interior_subset hz).1

omit W' in
/-- The image of this part, an open set. -/
theorem img_open (i : ι) : points (win (localCoord (P i).F '' points (dom E i))) = localCoord (P i).F '' points (dom E i) := by
  have h := (W.chart_plane i).2
  exact (QuantumZipper.CA.isOpen_image_of_injOn' (dom E i).isOpen (h.diff.mono (dom_le i)) (h.inj.mono (dom_le i))).interior_eq

omit W' in
theorem g_pt (i : ι) {w : ℂ} (hw : w ∈ points (dom E i)) : pt (localCoord (g i) w) = g i (pt w) ∧ localCoord (g i) w ∈ H := by
  rw [W.dom_points i] at hw
  have h1 := W.ghalf i ⟨S13C0.pt_mem.2 hw.1, hw.2⟩
  have h2 : pt (localCoord (g i) w) = g i (pt w) := pt_value fun h => pole_not_half (h ▸ h1)
  exact ⟨h2, S13C0.pt_mem.1 (h2 ▸ h1)⟩

omit W' in
/-- In a piece the pasted map is the map of the charts. -/
theorem psiC_piece (i : ι) {w : ℂ} (hw : w ∈ points (dom E i)) :
    psiC x φ P Q g (localCoord (P i).F w) = localCoord (Q i).F (localCoord (g i) w) := by
  have hw' := hw
  rw [W.dom_points i] at hw'
  show value (psi x φ P Q g (pt (localCoord (P i).F w))) = value ((Q i).F (pt (localCoord (g i) w)))
  rw [← (W.chart_plane i).1 w hw'.1, W.psi_piece i (subset_closure (S13C0.pt_mem.2 hw'.1)) hw'.2, (W.g_pt i hw).1]

variable (hE : E i₀ ⊆ closure half)
include hE

omit W' in
theorem img_sub (i : ι) : localCoord (P i).F '' points (dom E i) ⊆ H ∩ offHole (P i₀) (E i₀) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [W.dom_points i] at hw
  have h1 := (W.chart_plane i).2.maps (show w ∈ points hWin from hw.1)
  refine ⟨h1, subset_closure (S13C0.pt_mem.2 h1), ?_⟩
  rw [← (W.chart_plane i).1 w hw.1]
  exact W.not_in_hole hE (S13C0.pt_mem.2 hw.1) hw.2

omit W' hE in
theorem img_cover {z : ℂ} (hz : z ∈ H ∩ offHole (P i₀) (E i₀)) (hn : z ∉ x.c.finiteTrace) :
    ∃ i, z ∈ localCoord (P i).F '' points (dom E i) := by
  obtain ⟨i, w, hw, e⟩ := W.in_piece (S13C0.pt_mem.2 hz.1) hn
  obtain ⟨w, hw', rfl⟩ := hw
  have h1 : pt w ∉ E i := W.not_hole (subset_closure (S13C0.pt_mem.2 hw')) (e ▸ hz.2.2)
  refine ⟨i, w, by rw [W.dom_points i]; exact ⟨hw', h1⟩, OnePoint.coe_injective ?_⟩
  exact ((W.chart_plane i).1 w hw').symm.trans e

omit W' in
theorem set_open : IsOpen (H ∩ offHole (P i₀) (E i₀)) := by
  obtain ⟨_, _, c⟩ := W.chart i₀
  have h1 : IsClosed ((P i₀).F '' E i₀) :=
    (((W.closed i₀).isCompact).image_of_continuousOn (c.1.2.mono hE)).isClosed
  have h2 : H ∩ offHole (P i₀) (E i₀) = H \ pt ⁻¹' ((P i₀).F '' E i₀) := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, subset_closure (S13C0.pt_mem.2 h.1), h.2⟩⟩
  rw [h2]; exact QuantumZipper.isOpen_H.sdiff (h1.preimage OnePoint.continuous_coe)

variable (hr : PairRem H x.c.finiteTrace y.c.finiteTrace) (hg : ∀ i, Conf (localCoord (g i)) (dom E i) hWin)
include hr hg

/-- **The pasted map is conformal.** -/
theorem psiC_diff : DifferentiableOn ℂ (psiC x φ P Q g) (H ∩ offHole (P i₀) (E i₀)) := by
  refine hr _ inter_subset_left (W.set_open hE) _ ((W.psiC_cont W' hE).mono inter_subset_right)
    ((W.psiC_bij W').injOn.mono inter_subset_right) (fun z hz => W.psiC_trace W' hz.1.2 hz.2) ?_
  rintro z ⟨hz, hn⟩
  obtain ⟨i, hi⟩ := W.img_cover hz hn
  have hp := (W.chart_plane i).2
  have hq := (W'.chart_plane i).2
  have ho := W.img_open i
  have hinv := conf_inv (p := localCoord (P i).F) (V := dom E i) (U := hWin)
    ⟨hp.diff.mono (dom_le i), hp.inj.mono (dom_le i), hp.maps.mono_left (dom_le i)⟩ ho
  have hd : DifferentiableOn ℂ (psiC x φ P Q g) (localCoord (P i).F '' points (dom E i)) := by
    have h1 := hq.diff.comp ((hg i).diff.comp hinv.diff hinv.maps) ((hg i).maps.comp hinv.maps)
    rw [ho] at h1
    refine h1.congr ?_
    rintro _ ⟨w, hw, rfl⟩
    show _ = localCoord (Q i).F (localCoord (g i) (Function.invFunOn (localCoord (P i).F) (points (dom E i)) (localCoord (P i).F w)))
    have h2 : Function.invFunOn (localCoord (P i).F) (points (dom E i)) (localCoord (P i).F w) = w :=
      (hp.inj.mono (dom_le i)).leftInvOn_invFunOn hw
    rw [h2]
    exact W.psiC_piece i hw
  have ho' : IsOpen (localCoord (P i).F '' points (dom E i)) := ho ▸ (win _).isOpen
  exact ((hd z hi).differentiableAt (ho'.mem_nhds hi)).differentiableWithinAt

theorem psiC_conf : Conf (psiC x φ P Q g) (win (H ∩ offHole (P i₀) (E i₀))) hWin := by
  have h : points (win (H ∩ offHole (P i₀) (E i₀))) = H ∩ offHole (P i₀) (E i₀) := (W.set_open hE).interior_eq
  refine ⟨?_, ?_, ?_⟩ <;> rw [h]
  exacts [W.psiC_diff W' hE hr hg, (W.psiC_bij W').injOn.mono inter_subset_right, W.psiC_half W']

/-- **The pasted map carries the field.** -/
theorem psiC_field (hx : NegSobolev (1 / 8) x.h) (hy : NegSobolev (1 / 8) y.h) (hT : S15O1.IsThin hWin x.c.finiteTrace)
    (hf : ∀ i, chg 2 (dom E i) (localCoord (g i)) (chg 2 hWin (localCoord (Q i).F) y.h) =
      restrictField (dom E i) (chg 2 hWin (localCoord (P i).F) x.h)) :
    chg 2 (win (H ∩ offHole (P i₀) (E i₀))) (psiC x φ P Q g) y.h = restrictField (win (H ∩ offHole (P i₀) (E i₀))) x.h := by
  have h : points (win (H ∩ offHole (P i₀) (E i₀))) = H ∩ offHole (P i₀) (E i₀) := (W.set_open hE).interior_eq
  have hle : win (H ∩ offHole (P i₀) (E i₀)) ≤ hWin := fun z hz => (interior_subset hz).1
  have hO : ∀ i, win (localCoord (P i).F '' points (dom E i)) ≤ win (H ∩ offHole (P i₀) (E i₀)) := fun i z hz => by
    show z ∈ points (win _)
    rw [h]; exact W.img_sub hE i (interior_subset hz)
  refine field_glue 2 hx hy hT hle (W.psiC_conf W' hE hr hg) (fun i => win (localCoord (P i).F '' points (dom E i))) hO
    (fun z hz hn => ?_) fun i => ?_
  · rw [h] at hz
    obtain ⟨i, hi⟩ := W.img_cover hz hn
    exact ⟨i, by rw [W.img_open i]; exact hi⟩
  · exact field_piece 2 (dom_le i) (W.chart_plane i).2 (W'.chart_plane i).2 (hg i) (W.img_open i) ((hO i).trans hle)
      (fun w hw => W.psiC_piece i hw) (hf i)

end

end Way

end CriticalFK.P439
