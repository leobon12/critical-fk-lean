import CriticalFK.P1081Plan
import CriticalFK.P1064Plan

/-! P1183: the chart `x ↦ 1/(x - a)` of the sphere on sides of walls, charts,
and boundary components. The point `a` lies off the closure of the parent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1183
open S10 P801 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.SphereRiemann (HoloAt)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The inverse chart in coordinates. -/
def bk (a w : ℂ) : ℂ := w⁻¹ + a

theorem toPole_bk (a : ℂ) {w : ℂ} (hw : w ≠ 0) : toPole a (pt (bk a w)) = pt w := by
  rw [toPole_apply_pt, bk, add_sub_cancel_right, invert_pt_of_ne (inv_ne_zero hw), inv_inv]

theorem mem_image_iff (a : ℂ) {w : ℂ} (hw : w ≠ 0) (A : Region) :
    pt w ∈ toPole a '' A ↔ pt (bk a w) ∈ A := by
  rw [← toPole_bk a hw, (toPole a).injective.mem_set_image]

theorem zero_mem_iff (a : ℂ) (A : Region) : pt 0 ∈ toPole a '' A ↔ pole ∈ A := by
  rw [show pt 0 = toPole a pole from rfl, (toPole a).injective.mem_set_image]

theorem pole_mem_iff (a : ℂ) (A : Region) : pole ∈ toPole a '' A ↔ pt a ∈ A := by
  rw [← toPole_self a, (toPole a).injective.mem_set_image]

theorem bk_ne (a : ℂ) {w : ℂ} (hw : w ≠ 0) : bk a w ≠ a := by
  rw [bk, Ne, add_eq_right]; exact inv_ne_zero hw

theorem bk_inv (a : ℂ) {z : ℂ} : bk a (z - a)⁻¹ = z := by
  rw [bk, inv_inv, sub_add_cancel]

theorem holoAt_toPole (a z : ℂ) (h : toPole a (pt z) ≠ pole) : HoloAt (toPole a) z := by
  have hz : z - a ≠ 0 := fun h0 => h (by rw [sub_eq_zero.1 h0, toPole_self])
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - a)⁻¹) z :=
    (differentiableAt_id.sub_const a).inv hz
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun (continuous_id.sub continuous_const) continuous_const).mem_nhds hz]
    with w hw
  show value (toPole a (pt w)) = _
  have hw' : w - a ≠ 0 := hw
  rw [toPole_apply_pt, invert_pt_of_ne hw']; rfl

theorem holoAt_symm (a z : ℂ) (h : (toPole a).symm (pt z) ≠ pole) : HoloAt (toPole a).symm z := by
  refine SphereRiemann.holoAt_toPole_symm a fun h0 => h ?_
  rw [h0, Homeomorph.symm_apply_eq]; rfl

theorem ext_push (a : ℂ) {f : SphereMap} {V : Region} (hf : Extended f disc V) :
    Extended (toPole a ∘ f) disc (toPole a '' V) :=
  N23_1.extended_postcompose hf (holoAt_toPole a)

theorem ext_back (a : ℂ) {f : SphereMap} {V : Region} (hf : Extended f disc (toPole a '' V)) :
    Extended ((toPole a).symm ∘ f) disc V := by
  have h := N23_1.extended_postcompose hf (holoAt_symm a)
  rwa [image_image, show (fun x => (toPole a).symm (toPole a x)) = id from
    funext fun x => (toPole a).symm_apply_apply x, image_id] at h

theorem arc_push (a : ℂ) {Q E : Region} (h : ProperBoundaryComponent Q E) :
    ProperBoundaryComponent (toPole a '' Q) (toPole a '' E) := by
  obtain ⟨f, hf, hi, I, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨toPole a ∘ f, ext_push a hf, (toPole a).injective.comp_injOn hi, I, h1, h2, h3, h4,
    fun t ht => mem_image_of_mem _ (h5 t ht), ?_, ?_, h8⟩
  · rw [← (toPole a).image_frontier]; exact mem_image_of_mem _ h6
  · rw [← (toPole a).image_frontier]; exact mem_image_of_mem _ h7

/-- The moved wall. -/
abbrev mv (a : ℂ) (W : S10.Wall) : S10.Wall := P1018.mapWall (toPole a) W

theorem mv_valid (a : ℂ) {W : S10.Wall} (hW : W.Valid) : (mv a W).Valid :=
  P204.wallImage_valid _ hW

theorem mv_side (a : ℂ) {W : S10.Wall} (hW : W.Valid) (s : Side) :
    (mv a W).side s = toPole a '' W.side s := P1064.side_mapWall _ hW s

theorem mv_points (a : ℂ) {W : S10.Wall} (hW : W.Valid) (s : Side) {w : ℂ} (hw : w ≠ 0) :
    w ∈ points (sideWindow (mv a W) s) ↔ bk a w ∈ points (sideWindow W s) := by
  rw [P206.points_side, P206.points_side, mv_side a hW]
  exact mem_image_iff a hw _

/-- A finite point strictly outside a side. -/
theorem exists_pole {W : S10.Wall} (hW : W.Valid) (s : Side) :
    ∃ a : ℂ, pt a ∉ closure (W.side s) := by
  have ho : ∀ s, IsOpen (W.side s) := fun s => by
    cases s
    · exact P205.isOpen_left W
    · exact P206.isOpen_right W
  have hd : Disjoint (W.side s) (W.side s.opp) := by
    have h : Disjoint W.left W.right := disjoint_sdiff_right
    cases s
    · exact h
    · exact h.symm
  have hn : (W.side s.opp).Nonempty := (P205.sideChart_spec hW s.opp).1.1.2.1.2.nonempty
  obtain ⟨x, hx, a, rfl⟩ := OnePoint.denseRange_coe.inter_open_nonempty _ (ho s.opp) hn
  exact ⟨a, fun h => (hd.closure_left (ho s.opp)).le_bot ⟨h, hx⟩⟩

section Parent
variable {a : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (ha : pt a ∉ closure (W.side s))
include hW ha

theorem mv_onSphere : onSphere (sideWindow (mv a W) s) = (mv a W).side s := by
  show pt '' points _ = _
  rw [P206.points_side]
  refine image_preimage_pt ?_
  rw [mv_side a hW, pole_mem_iff]
  exact fun h => ha (subset_closure h)

theorem mv_bounded : S43.BoundedDisk (sideWindow (mv a W) s) := by
  refine ⟨⟨_, (mv_onSphere hW ha).symm ▸ (P205.sideChart_spec (mv_valid a hW) s).1.1⟩, ?_⟩
  have h1 : (pt ⁻¹' (closure (W.side s))ᶜ) ∈ 𝓝 a :=
    (isClosed_closure.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds ha
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  by_cases h0 : w = 0
  · rw [h0, norm_zero]; positivity
  have h2 := (mv_points a hW s h0).1 hw
  rw [P206.points_side] at h2
  have h3 : bk a w ∉ ball a r := fun h => hb h (subset_closure h2)
  rw [mem_ball, not_lt, dist_eq_norm, bk, add_sub_cancel_right, norm_inv] at h3
  exact (le_inv_comm₀ hr (norm_pos_iff.2 h0)).1 h3

/-- The inverse chart is a conformal bijection of the punctured new parent onto the old one. -/
theorem bk_conf {V : Window} (hV : points V = points (sideWindow (mv a W) s) \ {0}) :
    IsConformalBijection (bk a) V (sideWindow W s) := by
  have hv : ∀ w ∈ (V : Set ℂ), w ≠ 0 ∧ bk a w ∈ points (sideWindow W s) := fun w hw => by
    have h : w ∈ points (sideWindow (mv a W) s) \ {0} := hV ▸ hw
    exact ⟨h.2, (mv_points a hW s h.2).1 h.1⟩
  refine ⟨fun w hw => ((differentiableAt_inv (hv w hw).1).add_const a).differentiableWithinAt,
    fun w hw => (hv w hw).2, fun w _ w' _ h => inv_injective (add_right_cancel h), fun z hz => ?_⟩
  have hz' : z ∈ points (sideWindow W s) := hz
  have hza : z - a ≠ 0 := fun h => ha (subset_closure (by
    rw [P206.points_side, sub_eq_zero.1 h] at hz'; exact hz'))
  refine ⟨(z - a)⁻¹, ?_, bk_inv a⟩
  show _ ∈ points V
  rw [hV]
  exact ⟨(mv_points a hW s (inv_ne_zero hza)).2 (by rwa [bk_inv]), inv_ne_zero hza⟩

end Parent
end CriticalFK.P1183
