import CriticalFK.P738Nice
import CriticalFK.P738Cells

/-! Coverage of a half-layer by walls which touch the rim. Only finitely many
walls are large, and each half-cell reaches the rim. -/
set_option autoImplicit false
noncomputable section
open Set Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 S11 P221

/-- The wall bounds a half-cell and has a point off the node. -/
def Rims (N : HalfNode) (V : S10.Wall) : Prop :=
  ∃ q i, CellIndex N.domain (P211.HL N) i ∧ (P211.ch N i).domain = sideWindow V q ∧
    ∃ u ∈ V.loop.trace, u ∉ onSphere N.domain

section
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
  (hp : ∀ V, Occurs S V → pole ∉ V.loop.trace) {N : HalfNode} (hN : PNice N)
include hS hp hN

theorem rims_sub {V : S10.Wall} (hV : Occurs S V) (h : Rims N V) :
    V.loop.trace ⊆ pt '' (P211.HL N).trace := by
  obtain ⟨q, i, hi, he, _⟩ := h
  have htr := side_trace_eq_planar_frontier (P202.valid_of hS hV) (hp V hV) q
  rw [← he] at htr
  rw [htr]
  exact image_mono (P211.frontier_cell hN.two.A.frontier i)

theorem rims_touch {V : S10.Wall} (hV : Occurs S V) (h : Rims N V) :
    (V.loop.trace ∩ frontier (onSphere N.domain)).Nonempty := by
  have hsub := rims_sub hS hp hN hV h
  obtain ⟨q, i, hi, he, u, hu, huN⟩ := h
  obtain ⟨z, hz, rfl⟩ := hsub hu
  refine ⟨pt z, hu, ?_, fun hh => huN (interior_subset hh)⟩
  have hh : z ∈ pt ⁻¹' closure (onSphere N.domain) := by
    rw [preimage_closure_pt]
    have he : pt ⁻¹' (onSphere N.domain) = points N.domain := Set.ext fun _ => P211.pt_mem
    rw [he]
    exact hN.two.A.closure hz
  exact hh

variable {b : Bool} (hE : ∀ i, CellIndex N.domain (P211.HL N) i →
  (P211.ch N i).mean = N.mean + P211.sg b → PlanarWallSide S (P211.ch N i).domain)
include hE

theorem attached_cover : AttachedWallCover S N := by
  intro z hz hzL
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (P209.isOpen_onSphere N.domain) (pt z) ⟨z, hz, rfl⟩
  set r := r₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  let A : Set ℕ := {m | ∃ V, S m = some V ∧ r ≤ V.loop.diameter}
  have hA : A.Finite := hS.2.2.1 r hr0
  let F : Set Sph := ⋃ m ∈ A, {x | ∃ V, S m = some V ∧ Rims N V ∧ x ∈ V.loop.trace}
  have hF : IsClosed F := by
    refine hA.isClosed_biUnion fun m ⟨V, hV, _⟩ => ?_
    by_cases hp : Rims N V
    · have : {x | ∃ V, S m = some V ∧ Rims N V ∧ x ∈ V.loop.trace} = V.loop.trace := by
        ext x
        refine ⟨fun ⟨V', h1, _, h3⟩ => ?_, fun h => ⟨V, hV, hp, h⟩⟩
        rw [hV] at h1; cases h1; exact h3
      rw [this]; exact P209.isClosed_trace _
    · have : {x | ∃ V, S m = some V ∧ Rims N V ∧ x ∈ V.loop.trace} = ∅ := by
        refine eq_empty_of_forall_notMem fun x ⟨V', h1, h2, _⟩ => ?_
        rw [hV] at h1; cases h1; exact hp h2
      rw [this]; exact isClosed_empty
  have hmem : pt z ∈ F := by
    rw [← hF.closure_eq, _root_.mem_closure_iff]
    intro G hG hzG
    obtain ⟨n, hn1, hn2⟩ := P201.exists_bl ((hG.inter isOpen_ball).preimage P211.cont_pt)
      (z := z) ⟨hzG, mem_ball_self hr0⟩
    obtain ⟨i, hi, hl, ⟨w, hwn, hwi⟩, hc⟩ := hN.touch b z hz hzL _ (P201.bl n).isOpen hn1
    have hm : (P211.ch N i).mean = N.mean + P211.sg b := by
      change (P211.HL N).label i / heightGap = _
      rw [hl, ← add_mul, mul_div_cancel_right₀ _ heightGap_pos.ne']
    obtain ⟨V, hV, q, he⟩ := hE i hi hm
    have hVv := P202.valid_of hS hV
    have hsub := P214.cell_subset N.domain (P211.HL N) i
    have htr : V.loop.trace = pt '' frontier (points (P211.ch N i).domain) := by
      rw [he]
      exact side_trace_eq_planar_frontier hVv (hp V hV) q
    obtain ⟨x, hx1, hx2⟩ := P211.meets_frontier (P201.bl_conn n) (P211.ch N i).domain.isOpen
      ⟨w, hwn, hwi⟩ ⟨z, hn1, fun h => (hsub h).2 hzL⟩
    have hx : pt x ∈ V.loop.trace := htr ▸ ⟨x, hx2, rfl⟩
    obtain ⟨u, hu, huN⟩ := not_subset.1 hc
    have hu2 : pt u ∈ V.loop.trace := htr ▸ ⟨u, ⟨hu, fun h =>
      huN ((hsub (interior_subset h)).1)⟩, rfl⟩
    have hu3 : pt u ∉ onSphere N.domain := fun h => huN (P211.pt_mem.1 h)
    obtain ⟨m, hm⟩ := hV
    refine ⟨pt x, (hn2 hx1).1, mem_iUnion₂.2
      ⟨m, ⟨V, hm, ?_⟩, V, hm, ⟨q, i, hi, he, _, hu2, hu3⟩, hx⟩⟩
    have h5 : dist (pt x) (pt u) ≤ V.loop.diameter :=
      dist_le_diam_of_mem (P209.isClosed_trace _).isCompact.isBounded hx hu2
    have h6 : dist (pt x) (pt z) < r := (hn2 hx1).2
    have h7 : r₀ ≤ dist (pt u) (pt z) := not_lt.1 fun h => hu3 (hball h)
    have h8 := dist_triangle_left (pt u) (pt z) (pt x)
    have h9 : r₀ = 2 * r := by simp only [hr]; ring
    linarith
  obtain ⟨m, _, V, hV, hw, hzV⟩ := mem_iUnion₂.1 hmem
  exact ⟨V, ⟨m, hV⟩, rims_sub hS hp hN ⟨m, hV⟩ hw, hzV, rims_touch hS hp hN ⟨m, hV⟩ hw⟩
end

end CriticalFK.P738
