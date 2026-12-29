import CriticalFK.P221PlaneCells
import CriticalFK.P221RawCover

/-! Local half-layer coverage, including exterior sides. Only the planar
frontier of a wall side is used; its spherical side may contain the pole. -/
noncomputable section
open Set Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

def PlanarPW (N : HalfNode) (V : S10.Wall) : Prop :=
  ∃ q i, CellIndex N.domain (HL N) i ∧ (ch N i).domain = sideWindow V q ∧
    ∃ u w, u ≠ w ∧ u ∈ V.loop.trace ∧ w ∈ V.loop.trace ∧
      u ∉ onSphere N.domain ∧ w ∉ onSphere N.domain

section
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
  (hp : ∀ V, Occurs S V → pole ∉ V.loop.trace)
  {N : HalfNode} (hframe : LayerFrame N.domain (HL N) (N.mean * heightGap))
include hS hp hframe

theorem planarPW_sub {V : S10.Wall} (hV : Occurs S V) (h : PlanarPW N V) :
    V.loop.trace ⊆ pt '' (HL N).trace := by
  obtain ⟨q, i, hi, he, _⟩ := h
  have htr := side_trace_eq_planar_frontier (P202.valid_of hS hV) (hp V hV) q
  rw [← he] at htr
  rw [htr]
  exact image_mono (frontier_cell hframe.frontier i)

theorem planarPW_touches_rim {V : S10.Wall} (hV : Occurs S V) (h : PlanarPW N V) :
    (V.loop.trace ∩ frontier (onSphere N.domain)).Nonempty := by
  have hsub := planarPW_sub hS hp hframe hV h
  obtain ⟨q, i, hi, he, u, w, hne, hu, hw, huN, hwN⟩ := h
  obtain ⟨z, hz, rfl⟩ := hsub hu
  refine ⟨pt z, hu, ?_, fun hh => huN (interior_subset hh)⟩
  have hh : z ∈ pt ⁻¹' closure (onSphere N.domain) := by
    rw [preimage_closure_pt]
    change z ∈ closure (pt ⁻¹' (pt '' points N.domain))
    have he : pt ⁻¹' (pt '' points N.domain) = points N.domain :=
      Set.ext fun _ => P211.pt_mem
    rw [he]
    exact hframe.closure hz
  exact hh

variable (hl : Link N) {b : Bool}
  (hE : ∀ i, CellIndex N.domain (HL N) i → (ch N i).mean = N.mean + sg b →
    PlanarWallSide S (ch N i).domain)
include hl hE

omit hframe in
/-- Near a point of the node, the half-layer is covered by finitely many walls. -/
theorem planar_near_fin {z : ℂ} (hz : z ∈ points N.domain) : ∃ O : Set Sph, IsOpen O ∧ pt z ∈ O ∧ O ⊆ onSphere N.domain ∧
    ∃ A : Set ℕ, A.Finite ∧ ∀ y : ℂ, pt y ∈ O → y ∈ (HL N).trace →
      ∃ m ∈ A, ∃ V, S m = some V ∧ PlanarPW N V ∧ pt y ∈ V.loop.trace := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_onSphere N.domain) (pt z) ⟨z, hz, rfl⟩
  set r := r₀ / 3 with hr
  have hr0 : 0 < r := by positivity
  let A : Set ℕ := {m | ∃ V, S m = some V ∧ r ≤ V.loop.diameter}
  have hA : A.Finite := hS.2.2.1 r hr0
  refine ⟨ball (pt z) r, isOpen_ball, mem_ball_self hr0, (ball_subset_ball (by simp only [hr]; linarith)).trans hball,
    A, hA, fun y hy hyA => ?_⟩
  let F : Set Sph := ⋃ m ∈ A, {x | ∃ V, S m = some V ∧ PlanarPW N V ∧ x ∈ V.loop.trace}
  have hF : IsClosed F := by
    refine hA.isClosed_biUnion fun m ⟨V, hV, _⟩ => ?_
    by_cases hp : PlanarPW N V
    · have : {x | ∃ V, S m = some V ∧ PlanarPW N V ∧ x ∈ V.loop.trace} = V.loop.trace := by
        ext x
        refine ⟨fun ⟨V', h1, _, h3⟩ => ?_, fun h => ⟨V, hV, hp, h⟩⟩
        rw [hV] at h1; cases h1; exact h3
      rw [this]; exact P209.isClosed_trace _
    · have : {x | ∃ V, S m = some V ∧ PlanarPW N V ∧ x ∈ V.loop.trace} = ∅ := by
        refine eq_empty_of_forall_notMem fun x ⟨V', h1, h2, _⟩ => ?_
        rw [hV] at h1; cases h1; exact hp h2
      rw [this]; exact isClosed_empty
  have hmem : pt y ∈ F := by
    rw [← hF.closure_eq, _root_.mem_closure_iff]
    intro G hG hyG
    have hyN : y ∈ points N.domain := pt_mem.1 (hball (ball_subset_ball (by simp only [hr]; linarith) hy))
    obtain ⟨n, hn1, hn2⟩ := P201.exists_bl (((hG.inter isOpen_ball).preimage cont_pt).inter N.domain.isOpen)
      (z := y) ⟨⟨hyG, hy⟩, hyN⟩
    obtain ⟨i, k, l, hi, hm, ⟨m, hm1, hm2⟩, hd, hk, hl⟩ := hl b n (fun w hw => (hn2 hw).2) ⟨y, hyA, hn1⟩
    obtain ⟨V, hV, q, he⟩ := hE i hi hm
    have hVv := P202.valid_of hS hV
    have hsub := P214.cell_subset N.domain (HL N) i
    have hEN : points (ch N i).domain ⊆ points N.domain := hsub.trans sdiff_subset
    have htr : V.loop.trace = pt '' frontier (points (ch N i).domain) := by
      rw [he]
      exact side_trace_eq_planar_frontier hVv (hp V hV) q
    obtain ⟨x, hx1, hx2⟩ := meets_frontier (P201.bl_conn n) (ch N i).domain.isOpen ⟨_, hm2, hm1⟩
      ⟨y, hn1, fun h => (hsub h).2 hyA⟩
    have hx : pt x ∈ V.loop.trace := htr ▸ ⟨x, hx2, rfl⟩
    have hcon : ∀ k, ¬ closure (points ((ch N i).domain ⊓ P201.bl k)) ⊆ points N.domain →
        ∃ u : ℂ, u ∈ closure (P201.bl k : Set ℂ) ∧ pt u ∈ V.loop.trace ∧ pt u ∉ onSphere N.domain := fun k hk => by
      obtain ⟨u, hu, huN⟩ := not_subset.1 hk
      refine ⟨u, closure_mono inter_subset_right hu, htr ▸ ⟨u, mem_front (closure_mono inter_subset_left hu)
        fun h => huN (hEN h), rfl⟩, fun h => huN (pt_mem.1 h)⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := hcon k hk
    obtain ⟨w, hw1, hw2, hw3⟩ := hcon l hl
    have hne : pt u ≠ pt w := fun h => disjoint_left.1 hd hu1 (inj_pt h ▸ hw1)
    obtain ⟨m, hm⟩ := hV
    refine ⟨pt x, (hn2 hx1).1.1, mem_iUnion₂.2 ⟨m, ⟨V, hm, ?_⟩, V, hm, ⟨q, i, hi, he, _, _, hne, hu2, hw2, hu3, hw3⟩, hx⟩⟩
    have h5 : dist (pt x) (pt u) ≤ V.loop.diameter :=
      dist_le_diam_of_mem (P209.isClosed_trace _).isCompact.isBounded hx hu2
    have h6 : dist (pt x) (pt z) < r := (hn2 hx1).1.2
    have h7 : r₀ ≤ dist (pt u) (pt z) := not_lt.1 fun h => hu3 (hball h)
    have h8 := dist_triangle_left (pt u) (pt z) (pt x)
    have h9 : r₀ = 3 * r := by simp only [hr]; ring
    linarith
  obtain ⟨m, hm, V, h⟩ := mem_iUnion₂.1 hmem
  exact ⟨m, hm, V, h⟩


theorem attachedWallCover_of_planar_cells : AttachedWallCover S N := by
  intro z hz hzL
  obtain ⟨O, ho, hzO, hON, A, hA, hcov⟩ := planar_near_fin hS hp hl hE hz
  obtain ⟨m, hm, V, hV, hw, hzV⟩ := hcov z hzO hzL
  exact ⟨V, ⟨m, hV⟩, planarPW_sub hS hp hframe ⟨m, hV⟩ hw, hzV,
    planarPW_touches_rim hS hp hframe ⟨m, hV⟩ hw⟩
end
end CriticalFK.P221
